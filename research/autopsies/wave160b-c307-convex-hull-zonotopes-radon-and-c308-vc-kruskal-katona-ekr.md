# Wave 160B — Continent 307 (Test 334) & Continent 308 (Test 335): Discrete & Lattice Convex Geometry (Pick / Zonotopes / `13/35` Radon / Ghost Tukey) & Extremal Set Systems (VC / Kruskal–Katona / EKR Single-Bit Kills / Hilton–Milner)

> **Wave Status:** Stage-1 Fast-Kill, Exact Proofs & Independent Zero-Float Replay Verification (`0` LOC Lean per `docs/METHODOLOGY.md`; Candidate Dossier `#120` queued for Stage-2 cross-model refereeing).
> - **Part I — Continent 307 (`Elimination Filter Test 334`):** Zero collinear $K\ge 3$ cycles on any real map & zero collinear divergent $qx+d$ orbits, paired with explicit finite-$N$ transverse-collinear refutations (`(43,65)[1], (17,13)[2], (13,5)[3]` on a single `3x+1` orbit); strict-vs-weak onion-peeling dichotomy ($L_{\mathrm{strict}} \ge \lceil N_{a=1}/2 \rceil$, exact equality on `347/407 = 85.3%` of real cycles, growing linearly `0.282 N` vs weak `3.49`); primitive $2K$-gon phase zonotopes with `0/407` collisions & exact Stanley Ehrhart count $\operatorname{Area}(Z_+)+K+1$ (`0` errors across `407` cycles + `456,843` brute-force grid points) + `46\times` $\rho_Z$ compression from same-$a$ quadratic cancellation; & exact **`13/35 = 37.143%`** Collatz ray-fan Sylvester degeneracy law (`400k` seeds; `42.784%` on real cycles) + **`91%` Ghost Helly–Tukey Centerpoints** (`154/370` real cycles). Independently replay-verified (`EXIT 0`, `4.37 s`).
> - **Part II — Continent 308 (`Elimination Filter Test 335`):** Exact VC/Littlestone theorem ($\mathrm{VC}(\mathcal{H}_{n,2^r})=\mathrm{Ldim}=r$) + **Coordinate-Locking Unique-Shattering Rigidity** ($\mathrm{Shat}_r(\mathcal{H}_{n,2^r})=1$ uniquely for all $n\ge r$ even $n=\infty$) + online-vs-PAC separation (`0%` `Ldim>VC` on Terras vs `68.35%` on odd `3x+1` orbits); refutation of EKR-star Kruskal–Katona compression (`100%` shadow saturation vs complement star `1.0000` KK optimality) & discovery of **Mod-3 Bipartite Shadow Compression** (`-35%` to `-50%` below random) on `3x+d` upward images; **`11` Zero-Float Karp Density-50% Single-Bit Kills** proving **every nontrivial `3x+1` cycle & divergent orbit MUST set bits `1`, `3`, `5`, AND `6`** (`j=3` 4-state mod-16 Lyapunov $\Phi=(0,0,-1,-2)$, `j=5: 5/3`, `j=6: 21/13`, $X_{\mathrm{crit}}\le 15.64$; exact `2`-adic negation duality kills `3x-1` EKR stars `j=1,3,5,6`; `3x+5` killed at `j=1,3,7`); & complete `404+3` atlas (`72` genuine Hilton–Milner non-star intersecting real cycles up to `K=24`, `91/407` Sperner antichains, `168/392` 3-sunflower-free, `3` exact KK extremizers). Independently replay-verified (`EXIT 0`, `4.24 s`).

---

## PART I — Continent 307 (Elimination Filter Test 334)

# Wave 160B-A — Continent 307 (Elimination Filter Test 334)
## Discrete & Lattice Convex Geometry of Collatz Phase-Space Point Clouds: 2D Convex-Hull Onion Peeling & Exact Pick's Theorem, Primitive $2K$-Gon Zonotopes & Stanley Ehrhart Counts, and Radon / Sylvester / Helly–Tukey Centerpoint Geometry

**Epistemic Legend:** `[P]` = Rigorous mathematical proof (exact integer/algebraic argument); `[C]` = Exact computational certification (`__int128` / 256-bit integer arithmetic, **zero** floating-point orientation tests, **zero** overflows); `[R]` = Literature reference; `[H]` = Honest epistemic barrier.

---

## Executive Summary & Gate-0 Assessment

Continent 307 opens a 100% virgin geometric domain (`0` prior entries across Continents 1–306 for `convex hull`, `pick's theorem`, `zonotope`, `minkowski sum`, `tverberg`, `helly`) by treating Collatz trajectories and cycles as 2D integer lattice point clouds in **phase space** $P_{\mathrm{phase}} = \{(x_t, x_{t+1}) \in \mathbb{Z}_{>0}^2\}$ and **time-altitude space** $P_{\mathrm{time}} = \{(t, x_t) \in \mathbb{Z}^2\}$. Every geometric predicate (orientation, strict convex hull, Pick's theorem, sorted-slope zonotope construction, Radon partition, and Tukey halfspace depth) is executed in **100% exact `__int128` and 256-bit integer arithmetic** across four C11 programs (`p1_convex_hull_pick.c`, `p2_zonotopes_minkowski.c`, `p3_radon_tverberg_helly.c`, `p4_404_cycles_convex.c`), replayed end-to-end via `replay.sh` (`exit 0`, total build+run `4,329 ms`, execution `2,566 ms`, `0` errors, `0` overflows).

### Headline Theorems `[P]`, Exact Certifications `[C]`, and Refutations

1. **Unconditional Zero-Area Kill for Cycles & Divergent Orbits `[P]` + Exact Finite-$N$ Counterexample Refutation (`p1_convex_hull_pick.c`):**
   - **Theorem 1.1A `[P]`:** No cycle of minimal period $K \ge 3$ on **any** real map $f : \mathbb{R} \to \mathbb{R}$ (and in particular no $qx+d$ map) and no divergent orbit ($x_t \to +\infty$) on any $qx+d$ map ($\gcd(q,2)=1, d \neq 0$) can have a zero-area (collinear) phase polygon $\operatorname{Area}(\operatorname{conv}(P_{\mathrm{phase}})) = 0$. For $K = 3$, the signed twice-area satisfies the exact universal identity $2A_{\mathrm{signed}} = -\frac{1}{2}((x_1-x_0)^2 + (x_2-x_1)^2 + (x_0-x_2)^2) < 0$ (`0 / 22` errors on real $K=3$ cycles; `0 / 392` collinear $K \ge 3$ cycles).
   - **Refutation `[P]` of the Naive Finite-$N$ Converse ("collinear $\iff$ constant $a_t$"):** For finite $N = 3$, collinearity does **not** imply constant $a_t$! Explicit exact transverse-collinear counterexamples (all 3 valuations pairwise distinct):
     - *Consecutive 3-step `3x+81` orbit:* $101 \xrightarrow{a=7} 3 \xrightarrow{a=1} 45 \xrightarrow{a=3} 27$ gives $(101,3), (3,45), (45,27)$ on $3x+7y=324$ (`2A = 0`).
     - *Consecutive 3-step `5x+175` orbit:* $37 \xrightarrow{a=3} 45 \xrightarrow{a=4} 25 \xrightarrow{a=2} 75$ gives $(37,45), (45,25), (25,75)$ on $5x+2y=275$ (`2A = 0`).
     - *Non-consecutive 3-point subset of a single `3x+1` orbit ($x_0=43$):* $(43,65)$ ($a=1$), $(17,13)$ ($a=2$), $(13,5)$ ($a=3$) all lie on $y = 2x - 21$ (`2A = 0`).
   - **Theorem 1.1B `[P]` (Two-Point Ray-Locking Lemma):** If two distinct positive phase points share $a_i = a_j = a$, no third positive point with $a_k \neq a$ can lie on their line; hence any transverse-collinear set of $N$ positive phase points MUST have all $N$ valuations pairwise distinct (`0` exceptions).

2. **Exact Boundary-GCD Law `[P]` & Strict-vs-Weak Onion-Peeling Dichotomy (`p1_convex_hull_pick.c`, `p4_404_cycles_convex.c`):**
   - **Theorem 1.2 `[P]`:** For any two distinct points on the same $a$-ray $2^a y = qx + d$ ($\gcd(q,2)=1$), $\gcd(|x_j - x_i|, |y_j - y_i|) = |x_j - x_i| / 2^a$ (`105,880` pairs verified across 4 maps, `0` errors). Consequently, the single upper $a=1$ convex-hull edge alone carries $(x_{\max}^{(1)} - x_{\min}^{(1)})/2$ boundary lattice points (giving `3x+1` phase clouds $\sim 10^{14}$ boundary points vs. $\sim 65$ for time-altitude clouds!).
   - **Theorem 1.3 `[P]` (Linear Strict-Onion Lower Bound & Logarithmic Weak-Onion Collapse):** Since the $a=1$ ray is a single supporting boundary edge of $\operatorname{conv}(P_{\mathrm{phase}})$, strict extreme-point peeling removes at most $2$ points per layer from the $a=1$ ray, unconditionally forcing $L_{\mathrm{strict}}(P_{\mathrm{phase}}) \ge \lceil N_{a=1}/2 \rceil$ (`0` violations across `2,000` trajectories and `407 / 407` real cycles; **hit with exact equality on `347 / 407 = 85.3%` of all real cycles!!**).
   - **Ray-Fan Compression (`[C]`):** At $N=200$, uniform 2D clouds obey Dalal's $L_{\mathrm{strict}} = L_{\mathrm{weak}} = 16.54 \approx 0.48 N^{2/3}$ with $h = 13.97$. Collatz `3x+1` phase clouds shatter this equality into opposite regimes: **vertex compression** ($h = 7.05$, half of uniform), **linear strict-onion explosion** ($L_{\mathrm{strict}} = 56.46 \approx 0.282 N$; Haar RW $50.24 = 0.251 N \to N/4$), and **logarithmic weak-onion collapse** ($L_{\mathrm{weak}} = 3.49$, nearly 5x shallower than uniform!).

3. **Primitive $2K$-Gon Phase Zonotope Theorem `[P]`, Exact Stanley Ehrhart Lattice Count, & Same-$a$ Quadratic Cancellation (`p2_zonotopes_minkowski.c`, `p4_404_cycles_convex.c`):**
   - **Theorem 2.1 `[P]` (Primitive Cycle Coprimality & Zero-Collision $2K$-Gon Theorem):** For **every** primitive cycle of $qx+d$ ($\gcd(x_0, \dots, x_{K-1}, |d|) = 1$) — even with composite $|d| > 1$! — every single transition satisfies $\gcd(x_t, x_{t+1}) = 1$ unconditionally (`0 / 5,951` non-coprime transitions across all `407` real cycles!). Consequently, all $K$ generator slopes $x_{t+1}/x_t$ are strictly distinct, $Z_+(C) = \sum_{t=0}^{K-1} [0, (x_t, x_{t+1})]$ is **always** an exact centrally-symmetric $2K$-gon with $B(Z_+) = 2K$ (`0 / 1,000` trajectory collisions and `0 / 407` cycle collisions), and by Stanley's Zonotope Ehrhart Theorem (`[R: Stanley 1980]`) / Pick's theorem:
     $$|Z_+(C) \cap \mathbb{Z}^2| = \operatorname{Area}(Z_+(C)) + K + 1 = \sum_{0 \le i < j < K} |x_i x_{j+1} - x_j x_{i+1}| + K + 1$$
     (`0 / 1,000` trajectory mismatches, `0 / 407` cycle mismatches, `0 / 40` brute-force lattice-enumeration errors over `456,843` grid points!).
   - **Theorem 2.2 `[P]` (Same-$a$ Quadratic Cancellation):** Whenever $a_i = a_j = a$, $|x_i x_{j+1} - x_j x_{i+1}| = \frac{|d| \cdot |x_i - x_j|}{2^a} = O(X)$ instead of $\Theta(X^2)$ (`135,095` pairs verified, `0` errors; $36.15\%$ of all pairs share $a$ yet contribute only $1.64 \times 10^{-5}$ of total zonotope area!). Combined with multiplicative peak dominance, the zonotope-to-hull ratio $\rho_Z = \operatorname{Area}(Z_+)/\operatorname{Area}(\operatorname{conv}(P))$ collapses **46x** below uniform 2D at $K=100$ (`29.67` vs `1,367.16`, with $\rho_Z/K^2 = 0.00297$ vs $0.13672$).
   - **Contrast (`Z_step` Collapses):** Unlike $Z_+$, time-step zonotopes $Z_{\mathrm{step}} = \sum [0, (1, x_{t+1}-x_t)]$ **do** suffer parallel-edge collapses (explicit `3x+1` witness: $33 \to 25$ and $13 \to 5$ both have $\Delta = -8$; `16 / 407` real cycles collapse to $2m$-gons with $m < K$), yet $|Z_{\mathrm{step}} \cap \mathbb{Z}^2| = \operatorname{Area}(Z_{\mathrm{step}}) + K + 1$ remains invariant (`0` errors!).

4. **Exact Collatz Ray-Fan Sylvester Anomaly (`13/35 = 37.1429%`) `[P]`+`[C]` & Ghost Helly–Tukey Centerpoints (`p3_radon_tverberg_helly.c`, `p4_404_cycles_convex.c`):**
   - **Theorem 3.1 `[P]`:** Under iid Haar valuations $a_t \sim \mathrm{Geom}(1/2)$, exact 4-step consecutive phase windows exhibit universal rational collinear degeneracies across all odd $q$:
     $$P(\text{4-collinear}) = \frac{1}{15} = 6.6667\%, \quad P(\text{3-collinear}) = \frac{32}{105} = 30.4762\%, \quad P(\ge\text{3-collinear}) = \frac{13}{35} = 37.1429\%$$
     (vs. $0.000\%$ for continuous 2D Sylvester clouds!). Certified across `400,000` independent 60-bit odd seeds (`3x+1`: `36.991%`, `3x-1`: `36.956%`, `3x+5`: `37.256%`, `5x+1`: `37.176%`, with `0` transverse degeneracies!).
   - **Asymptotic $d$-Invariance & `q=3` vs `q=5` Convexity Split `[C]`:** Conditioned on general position (the remaining $22/35$), Collatz windows are **more convex** than Sylvester's disk (`70.45%`) and square (`69.44%`), and separate cleanly by $q$: `3x+1`/`3x-1`/`3x+5` all converge to **`(2+2|gen) = 81.4%`** (`51.3%` unconditional), whereas `5x+1` drops to **`74.8%`** (`47.0%` unconditional) due to having two expansive rays ($a=1,2$). On the `404` real `3x+d` cycles (`5,855` cyclic 4-windows), cycle balance ($S/K \approx \log_2 3$) elevates $p_{a=1}$ to `53.592%`, driving degeneracy up to **`42.784%`** (`+5.64 pp` above `13/35`!).
   - **Ghost Helly–Tukey Centerpoint Phenomenon (`[C]`):** Exact integer $O(K \log K)$ Tukey depth (`0 / 601` brute-force mismatches) certifies Helly's Centerpoint Theorem ($D_{\mathrm{Tuk}}(q^*; P) \ge \lceil K/3 \rceil$) on **`1,100 / 1,100`** trajectories and **`370 / 370`** real $K \ge 4$ cycles (`100.0%`). Yet on `3x+1` phase clouds at $K=100$, only **`9 / 100`** clouds have a *discrete data point* $p \in P$ achieving $\lceil K/3 \rceil$ (vs. `100 / 100` for uniform 2D!), and **`154 / 370 = 41.62%`** of real cycles are **Ghost Centerpoint cycles** whose Helly centerpoint $q^*$ is forced into the forbidden angular gap $(3/4, 3/2)$ between the $a=1$ and $a=2$ rays!

5. **Complete `404 + 3` Real-Cycle Atlas Highlights (`p4_404_cycles_convex.c`):**
   - **Largest-$K$ Convex-Position Real Cycle ($h = K$):** `3x+173`, `K=7, S=17, xmin=37, xmax=193` (uniquely exploiting $N_a \le 2$ for every $a$; `0 / 315` cycles with $K \ge 8$ are in convex position!).
   - **Largest-$K$ Triangle Hull ($h=3$):** `3x+257`, `K=16, S=27, xmin=367, xmax=3829` (16 points enclosed by a 3-vertex triangle!).
   - **Deepest Strict Onion:** `L_strict = 25` on `3x+125, K=74, S=118, N_{a=1}=49` (hitting $\lceil 49/2 \rceil = 25$ exactly!); **Deepest Weak Onion:** `L_weak = 4` on `3x+197, K=69, S=141`.
   - **Deepest Discrete Tukey Depth:** `D_max = 26` (`26/89 = 0.2921`, itself a Ghost Centerpoint!) on the `K=89` record cycle `3x+253, S=162, xmin=13, xmax=117569`; highest fractional discrete Tukey depth for $K \ge 10$: `5/11 = 0.4545` on `3x+235, K=11`.

**Gate-0 Verdict:** **NO Gate-0 Collatz cycle/divergence breakthrough (`0` new `3x+1` cycle obstructions beyond constant-$a$ zero-area kills).** Every convex-geometric invariant discovered here (strict-vs-weak onion split, $2K$-gon primitive zonotopes, `13/35` Ray-Fan Sylvester anomaly, Ghost Helly centerpoints) holds universally across the entire $qx+d$ family — including all `404` real `3x+d` cycles and `3` `5x+1` cycles — and is therefore structurally blind to the arithmetic distinction between `d = +1` (no nontrivial cycles) and `d = -1, +5, +29, ...` (abundant cycles).

---

## Part 1: Phase-Space & Time-Altitude Lattice Polygons — Collinearity, Pick's Theorem & Onion Peeling (`p1_convex_hull_pick.c`)

### 1.1 Exact Collinearity Kill `[P]` and Finite-$N$ Counterexample Refutation

Let $T_{q,d}(x) = (qx + d)/2^{a(x)}$ on odd positive integers ($\gcd(q,2) = 1$, $q \ge 3$, $d$ odd nonzero), and let $P_{\mathrm{phase}} = \{(x_t, x_{t+1}) : 0 \le t < N\} \subset \mathbb{Z}_{>0}^2$.

**Theorem 1.1A `[P]` (Unconditional Zero-Area Kill for Cycles and Divergent Orbits).**
1. *Cycles ($K \ge 3$):* No cycle of minimal period $K \ge 3$ of **any** function $f : \mathbb{R} \to \mathbb{R}$ can have a collinear phase cloud $P_{\mathrm{phase}} = \{(x_t, x_{t+1})\}_{t=0}^{K-1}$.
   *Proof.* If all $K$ points lie on $Ax + By = C$, then $B \neq 0$ (since $x_0, \dots, x_{K-1}$ are distinct), so $x_{t+1} = mx_t + b$ for all $t \in \mathbb{Z}/K\mathbb{Z}$. If $m = 1$, $x_K = x_0 + Kb = x_0 \implies b = 0 \implies K = 1$, contradiction. If $m \neq 1$, setting $x^* = b/(1-m)$ gives $x_t - x^* = m^t(x_0 - x^*)$ with $x_0 \neq x^*$, forcing $m^K = 1$. Over $\mathbb{R}$, $m = -1$ is the only other root, forcing $f^2(x) = x$ and $K \le 2$, contradiction. $\square$
   *Remark (Exact $K=3$ Signed-Area Identity `[P]`):* Writing $u = x_1 - x_0$, $v = x_2 - x_1$, $w = x_0 - x_2$ ($u+v+w=0$), the signed twice-area of the 3-cycle triangle $\{(x_0,x_1),(x_1,x_2),(x_2,x_0)\}$ is identically:
   $$2A_{\mathrm{signed}} = (x_1 - x_0)(x_0 - x_1) - (x_2 - x_1)(x_2 - x_0) = -u^2 + vw = -(u^2 + uv + v^2) = -\frac{1}{2}(u^2 + v^2 + w^2) < 0.$$
2. *Divergent Orbits ($N = \infty, x_t \to +\infty$):* No divergent orbit of $T_{q,d}$ can have a collinear phase cloud.
   *Proof.* If all $(x_t, x_{t+1})$ lie on $y = mx + b$, then $q/2^{a_t} = m + (b - d/2^{a_t})/x_t \to m$ as $x_t \to +\infty$. Because $\{q/2^a : a \ge 1\}$ is discrete, $a_t \equiv a$ must be eventually constant for $t \ge t_0$, forcing $m = q/2^a, b = d/2^a$. Setting $x^* = d/(2^a - q)$ yields $(2^a - q)x_t - d = (q/2^a)^{t-t_0}((2^a - q)x_{t_0} - d) \in \mathbb{Z}$. Since $\gcd(q, 2^a) = 1$, $2^{a(t-t_0)}$ must divide the fixed nonzero integer $(2^a - q)x_{t_0} - d$ for all $t \ge t_0$, impossible. $\square$

**Refutation `[P]` of Naive Finite-$N$ Converse + Two-Point Ray-Locking Lemma:**
While constant $a_t \equiv a$ trivially implies $\operatorname{Area}(\operatorname{conv}(P_{\mathrm{phase}})) = 0$, the converse fails for finite $N = 3$ because a *transverse* line can intersect three distinct $a$-rays!

**Lemma 1.1B `[P]` (Two-Point Ray-Locking Lemma).** If two distinct positive phase points $(x_i, y_i), (x_j, y_j)$ share $a_i = a_j = a$, their line is $2^a y = qx + d$. A third positive point $(x_k, y_k)$ with $a_k \neq a$ lies on it iff $(qx_k + d)/2^{a_k} = (qx_k + d)/2^a \iff qx_k + d = 0$, impossible since $y_k > 0$. Therefore, **any transverse-collinear set of $N$ positive phase points must have all $N$ valuations pairwise distinct.** $\square$

| Counterexample Type | Map | Points $(x_t, x_{t+1})[a_t]$ | Transverse Line | Exact $2A_{\mathrm{signed}}$ |
| :--- | :--- | :--- | :--- | :---: |
| Consecutive 3-step | `3x+81` | $(101,3)[7],\ (3,45)[1],\ (45,27)[3]$ | $3x + 7y = 324$ | `0` |
| Consecutive 3-step | `5x+175` | $(37,45)[3],\ (45,25)[4],\ (25,75)[2]$ | $5x + 2y = 275$ | `0` |
| Non-consecutive (`3x+1`, $x_0=43$) | `3x+1` | $(43,65)[1],\ (17,13)[2],\ (13,5)[3]$ | $y = 2x - 21$ | `0` |

### 1.2 Exact Boundary-GCD Law `[P]` and Direct Brute-Force Pick Verification `[C]`

**Theorem 1.2 `[P]` (Exact Same-$a$ Boundary-GCD Law).** Let $(x_i, y_i)$ and $(x_j, y_j)$ be two distinct odd points on the $a$-ray $2^a y = qx + d$ with $\gcd(q, 2) = 1$. Subtracting gives $2^a(y_j - y_i) = q(x_j - x_i)$. Since $\gcd(q, 2^a) = 1$, $k := |x_j - x_i|/2^a \in \mathbb{Z}_{>0}$, $|y_j - y_i| = qk$, and:
$$\gcd(|x_j - x_i|, |y_j - y_i|) = \gcd(2^a k, qk) = k = \frac{|x_j - x_i|}{2^a}. \qquad \square$$

- **Certification (`p1_convex_hull_pick.c`):** Verified across `105,880` same-$a$ pairs on `3x+1`, `3x-1`, `3x+5`, `5x+1` (`0` errors; `0` Two-Point Ray-Locking errors).
- **Direct Brute-Force Pick Verification (`p1_convex_hull_pick.c`):** On `78` small `3x+1` phase polygons, every integer lattice point in the bounding box (`2,226,036` grid points total) was classified directly as interior, boundary, or outside and checked against exact Pick's theorem $2A = 2I + B - 2$: **`0` mismatches**.

**Table 1.1: Exact Pick Invariants across `200` Independent 46-Bit `3x+1` Trajectories (`0` overflows, `0` zero-area polygons)**

| Cloud | $N$ | $\mathbb{E}[h]$ | $\mathbb{E}[\log_{10}(2A)]$ | $\mathbb{E}[B]$ | $\mathbb{E}[I/A]$ | Zero-Area |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+1` Phase | 50 | `5.875` | `28.719` | `3.69 x 10^14` | `1.000000` | `0` |
| `3x+1` Phase | 100 | `6.380` | `28.807` | `4.83 x 10^14` | `1.000000` | `0` |
| `3x+1` Phase | 200 | `7.050` | `28.812` | `4.81 x 10^14` | `1.000000` | `0` |
| `3x+1` Time | 50 | `10.415` | `16.112` | `28.1` | `1.000000` | `0` |
| `3x+1` Time | 100 | `13.820` | `16.452` | `40.9` | `1.000000` | `0` |
| `3x+1` Time | 200 | `21.720` | `16.753` | `64.7` | `1.000000` | `0` |

Notice the **13-order-of-magnitude boundary-point explosion** of `3x+1` Phase (`B ~ 4.8 x 10^14`) over `3x+1` Time (`B ~ 64.7`): the single $a=1$ upper hull edge in phase space has primitive step vector $(2, 3)$, packing $(x_{\max}^{(1)} - x_{\min}^{(1)})/2$ integer lattice points onto one hull edge, whereas `3x+1` Time spans $\Delta t \le N$, bounding $B \le 2N = 400$ regardless of altitude!

### 1.3 Convex-Hull Onion-Peeling Dichotomy: Linear Strict Explosion vs. Logarithmic Weak Collapse

**Theorem 1.3 `[P]` (Strict-Vertex Onion Peeling Lower Bound).** For any positive phase cloud $P_{\mathrm{phase}}$ on $T_{q,d}$ containing $N_{a=1}$ distinct points on the steepest ray $y = (qx + d)/2$, every other point satisfies $y \le (qx + d)/4 < (qx + d)/2$ (for $qx + d > 0$), so all $N_{a=1}$ points lie on a single supporting boundary line of $\operatorname{conv}(P_{\mathrm{phase}})$. Each layer of strict extreme-point peeling removes at most the two extreme endpoints of the remaining $a=1$ subset; hence:
$$L_{\mathrm{strict}}(P_{\mathrm{phase}}) \ge \left\lceil \frac{N_{a=1}}{2} \right\rceil. \qquad \square$$

By contrast, **weak boundary-hull peeling** ($L_{\mathrm{weak}}$, stripping all points on $\partial\operatorname{conv}(P)$ in each layer) deletes the entire $a=1$ ray in Layer 1, the entire $a=2$ ray in Layer 2, and so on, collapsing to $O(\log N)$ layers! On continuous/uniform 2D clouds (zero collinear triples), $L_{\mathrm{strict}} \equiv L_{\mathrm{weak}} \asymp N^{2/3}$ (`[R: Dalal 2004]`) and $h \asymp \log N$ (`[R: Rényi–Sulanke 1963]`).

**Table 1.2: Convex-Hull Vertices $h(N)$ and Onion-Peeling Depths $L_{\mathrm{strict}}, L_{\mathrm{weak}}$ (`200` trajectories per row, `0` overflows)**

| Ensemble | $N$ | $\mathbb{E}[h]$ | $\mathbb{E}[L_{\mathrm{strict}}]$ | $\mathbb{E}[L_{\mathrm{weak}}]$ | $L_{\mathrm{strict}}/N$ | Check |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+1` Phase | 25 | `5.350` | `7.440` | `2.135` | `0.2976` | `a1_lb: 200/200` |
| `3x+1` Phase | 50 | `5.875` | `14.525` | `2.610` | `0.2905` | `a1_lb: 200/200` |
| `3x+1` Phase | 100 | `6.380` | `28.760` | `3.010` | `0.2876` | `a1_lb: 200/200` |
| `3x+1` Phase | 200 | `7.050` | `56.455` | `3.485` | `0.2823` | `a1_lb: 200/200` |
| `3x+1` Time | 25 | `8.195` | `4.240` | `4.240` | `0.1696` | `L_str = L_wk` |
| `3x+1` Time | 50 | `10.415` | `6.835` | `6.835` | `0.1367` | `L_str = L_wk` |
| `3x+1` Time | 100 | `13.820` | `10.440` | `10.440` | `0.1044` | `L_str = L_wk` |
| `3x+1` Time | 200 | `21.720` | `14.710` | `14.710` | `0.0736` | `L_str = L_wk` |
| `5x+1` Esc Phase | 25 | `5.180` | `6.690` | `2.410` | `0.2676` | `a1_lb: 200/200` |
| `5x+1` Esc Phase | 50 | `5.710` | `12.825` | `2.910` | `0.2565` | `a1_lb: 200/200` |
| `5x+1` Esc Time | 25 | `10.760` | `3.855` | `3.855` | `0.1542` | `L_str = L_wk` |
| `5x+1` Esc Time | 50 | `16.715` | `5.445` | `5.445` | `0.1089` | `L_str = L_wk` |
| Haar RW Phase | 25 | `5.715` | `6.625` | `2.380` | `0.2650` | `a1_lb: 200/200` |
| Haar RW Phase | 50 | `6.200` | `12.805` | `2.970` | `0.2561` | `a1_lb: 200/200` |
| Haar RW Phase | 100 | `6.940` | `25.205` | `3.510` | `0.2520` | `a1_lb: 200/200` |
| Haar RW Phase | 200 | `7.980` | `50.235` | `3.990` | `0.2512` | `a1_lb: 200/200` |
| Uniform $[0,10^6]^2$ | 25 | `8.345` | `4.250` | `4.250` | `0.1700` | $L/N^{2/3} = 0.50$ |
| Uniform $[0,10^6]^2$ | 50 | `9.925` | `6.675` | `6.675` | `0.1335` | $L/N^{2/3} = 0.49$ |
| Uniform $[0,10^6]^2$ | 100 | `12.190` | `10.505` | `10.505` | `0.1051` | $L/N^{2/3} = 0.49$ |
| Uniform $[0,10^6]^2$ | 200 | `13.965` | `16.540` | `16.540` | `0.0827` | $L/N^{2/3} = 0.48$ |

**Key Observations:**
- Unconditioned Haar RW phase clouds converge razor-sharply to $L_{\mathrm{strict}}/N \to \mathbf{1/4 = 0.2500}$ (`0.2512` at $N=200$), and escaping `5x+1` phase clouds match it (`0.2565` at $N=50$). The 46-bit `3x+1` trajectories conditioned on surviving $\ge 200$ steps sit at `0.2823` because survival conditioning gently enriches $a=1$ steps (`~56%` vs `50%`).
- Ray-fan compression cuts extreme hull vertices in half (`7.05` vs `13.97` at $N=200$) while opening a **16.2x gap** between strict onion depth (`56.46`) and weak boundary-ray depth (`3.49`)!

---

## Part 2: Primitive $2K$-Gon Phase Zonotopes, Quadratic Cancellation & Stanley Ehrhart Counts (`p2_zonotopes_minkowski.c`)

For a distinct-element trajectory or cycle $(x_0, \dots, x_{K-1})$ with $x_{t+1} = T_{q,d}(x_t) > 0$, define the positive-quadrant **Phase Zonotope** $Z_+ := \sum_{t=0}^{K-1} [0, (x_t, x_{t+1})]$ and **Time-Step Zonotope** $Z_{\mathrm{step}} := \sum_{t=0}^{K-1} [0, (1, x_{t+1} - x_t)]$.

### 2.1 Primitive Cycle Coprimality & Exact $2K$-Gon Stanley Ehrhart Theorem `[P]`

**Theorem 2.1 `[P]` (Primitive Coprimality, Exact $2K$-Gon Structure & Stanley Ehrhart Lattice Count).**
1. *Unconditional Transition Coprimality:* On **any** primitive cycle of $T_{q,d}$ ($\gcd(x_0, \dots, x_{K-1}, |d|) = 1$) — even when $|d| > 1$ is composite — every transition satisfies $\gcd(x_t, x_{t+1}) = 1$. Likewise, on any trajectory with $\gcd(x_0, d) = \gcd(q, d) = 1$, $\gcd(x_t, x_{t+1}) = 1$ holds for all $t \ge 0$.
   *Proof.* Suppose an odd prime $p$ divides $\gcd(x_t, x_{t+1})$. From $2^{a_t} x_{t+1} = qx_t + d$, we get $p \mid d$. Then $p \mid (qx_{t+1} + d) = 2^{a_{t+1}} x_{t+2}$; since $p$ is odd, $p \mid x_{t+2}$. By cyclic induction, $p \mid x_s$ for all $s$, so $p \mid \gcd(x_0, \dots, x_{K-1}, |d|) = 1$, contradiction. (For trajectories with $\gcd(q,d)=1$, backward induction gives $p \mid x_0$, contradicting $\gcd(x_0,d)=1$.) $\square$
2. *Zero Parallel-Edge Collapses:* Since $\mathbf{w}_t = (x_t, x_{t+1}) \in \mathbb{Z}_{>0}^2$ are distinct and primitive ($\gcd(x_t, x_{t+1}) = 1$), $\mathbf{w}_i \parallel \mathbf{w}_j \iff x_{i+1}/x_i = x_{j+1}/x_j \iff (x_i, x_{i+1}) = (x_j, x_{j+1})$. Thus all $K$ generator slopes are strictly distinct, and $Z_+$ is an **exact centrally-symmetric $2K$-gon** with $2K$ primitive edges ($B(Z_+) = 2K$).
3. *Exact Ehrhart Lattice Count (`[R: Stanley 1980]` / Pick):* Since $\operatorname{Area}(Z_+) = \sum_{0 \le i < j < K} |x_i x_{j+1} - x_j x_{i+1}| \in \mathbb{Z}$ and $B(Z_+) = 2K$, Pick's theorem ($I = A - B/2 + 1$) yields:
   $$|Z_+ \cap \mathbb{Z}^2| = I + B = \operatorname{Area}(Z_+) + \frac{B}{2} + 1 = \sum_{0 \le i < j < K} |x_i x_{j+1} - x_j x_{i+1}| + K + 1. \qquad \square$$

**Theorem 2.2 `[P]` (Same-$a$ Quadratic Determinant Cancellation).** Whenever $a_i = a_j = a$:
$$|x_i x_{j+1} - x_j x_{i+1}| = \left|\frac{x_i(qx_j + d) - x_j(qx_i + d)}{2^a}\right| = \frac{|d| \cdot |x_i - x_j|}{2^a} = O(X),$$
canceling the quadratic $qx_i x_j$ term identically, whereas $a_i \neq a_j$ yields $|q(2^{-a_j} - 2^{-a_i}) x_i x_j + O(X)| = \Theta(X^2)$. Under Haar measure, a fraction $\sum_{a \ge 1} 2^{-2a} = \mathbf{1/3}$ of all $\binom{K}{2}$ zonotope parallelogram tiles suffer quadratic collapse! $\square$

### 2.2 Exact Certifications & Zonotope-to-Hull Ratio Collapse (`p2_zonotopes_minkowski.c`)

- **1,000 Primitive Trajectories (`250` each on `3x+1`, `3x-1`, `3x+5` at $K=30$, and `5x+1` at $K=20$):**
  - `1,000 / 1,000` exact $2K$-gons: **`0` parallel-edge collisions, `0` non-primitive edges, `0` Pick $\neq$ Stanley errors**.
  - **Same-$a$ Quadratic Cancellation:** `135,095` pairs verified with **`0` errors**; same-$a$ pairs comprise `36.1458%` of all pairs (near Haar `33.3333%`) yet contribute only **`1.6407 x 10^{-5}`** (`0.0016%`) of total zonotope area!
- **Direct Brute-Force Lattice-Point Enumeration (`40` small `3x+1` zonotopes, $K=4..6$):** `456,843` integer lattice points enumerated directly inside the explicit $2K$-gons; **`0` errors** against $\operatorname{Area}(Z_+) + K + 1$.

**Table 2.1: Zonotope-to-Hull Area Ratio $\rho_Z = \operatorname{Area}(Z_+)/\operatorname{Area}(\operatorname{conv}(P))$ (`200` trajectories per row)**

| Ensemble | $K$ | $\mathbb{E}[\rho_Z]$ | Median $\rho_Z$ | $\mathbb{E}[\rho_Z]/K^2$ | Max $\rho_Z$ |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `3x+1` Phase | 10 | `11.93` | `9.69` | `0.11934` | `68.89` |
| `3x+1` Phase | 25 | `16.76` | `13.74` | `0.02682` | `75.85` |
| `3x+1` Phase | 50 | `20.32` | `14.36` | `0.00813` | `133.26` |
| `3x+1` Phase | 100 | `29.67` | `19.78` | `0.00297` | `312.79` |
| `5x+1` Esc Phase | 10 | `7.95` | `7.03` | `0.07953` | `20.16` |
| `5x+1` Esc Phase | 25 | `11.68` | `9.90` | `0.01868` | `43.80` |
| Uniform $[1,10^5]^2$ | 10 | `25.50` | `23.31` | `0.25500` | `59.04` |
| Uniform $[1,10^5]^2$ | 25 | `108.38` | `107.12` | `0.17340` | `171.29` |
| Uniform $[1,10^5]^2$ | 50 | `366.76` | `361.63` | `0.14671` | `493.62` |
| Uniform $[1,10^5]^2$ | 100 | `1367.16` | `1353.49` | `0.13672` | `1669.72` |

Uniform 2D clouds scale quadratically ($\rho_Z \sim 0.137 K^2$), whereas transient Collatz trajectories collapse **46x** below uniform at $K=100$ (`29.67` vs `1,367.16`) because multiplicative peak dominance inflates $\operatorname{Area}(\operatorname{conv}(P)) \asymp X_{\max}^2$ while most pairs satisfy $x_i x_j \ll X_{\max}^2$ and $1/3$ of all pairs cancel quadratically.

- **Time-Step Zonotope $Z_{\mathrm{step}}$ Collapse Audit:** Unlike $Z_+$, $Z_{\mathrm{step}} = \sum_{t=0}^{K-1} [0, (1, x_{t+1}-x_t)]$ merges parallel edges whenever $\Delta_t = x_{t+1} - x_t$ repeats (explicit `3x+1` witness: $33 \xrightarrow{a=2} 25$ and $13 \xrightarrow{a=3} 5$ both have $\Delta = -8$). On $K=40$ `3x+1` orbits, `1/200` small-seed trajectories collapsed (`0/200` on 35-bit seeds); even when $m < K$, merging $c_r$ parallel primitive vectors $(1, \Delta_r)$ preserves $B(Z_{\mathrm{step}}) = 2\sum c_r = 2K$, so $|Z_{\mathrm{step}} \cap \mathbb{Z}^2| = \operatorname{Area}(Z_{\mathrm{step}}) + K + 1$ holds with **`0` errors**.

---

## Part 3: Exact Radon Partitions, Collatz Ray-Fan Sylvester Anomaly (`13/35`), & Helly–Tukey Centerpoint Depth (`p3_radon_tverberg_helly.c`)

### 3.1 Exact Rational Collatz Ray-Fan Sylvester Anomaly `[P]`+`[C]`

For 4 distinct points $p_0, p_1, p_2, p_3 \in \mathbb{Z}^2$, the exact signed areas $D_0 = \operatorname{orient}(p_1,p_2,p_3)$, $D_1 = \operatorname{orient}(p_0,p_2,p_3)$, $D_2 = \operatorname{orient}(p_0,p_1,p_3)$, $D_3 = \operatorname{orient}(p_0,p_1,p_2)$ satisfy the exact Grassmann relation $D_0 p_0 - D_1 p_1 + D_2 p_2 - D_3 p_3 = \mathbf{0}$ with $s = (+D_0, -D_1, +D_2, -D_3)$ summing to $0$. Thus: all four $s_i = 0 \iff$ **Fully-Collinear**; exactly one $s_i = 0 \iff$ **Degenerate-Boundary** (3 collinear); all $s_i \neq 0$ with two `+`, two `-` $\iff$ **Radon `(2+2)` Convex Quad (`h=4`)**; three same sign, one opposite $\iff$ **Radon `(3+1)` Interior Triangle (`h=3`)**.

**Theorem 3.1 `[P]` (Exact Rational `13/35` Degeneracy Law).** For 4 consecutive Collatz steps with independent Haar valuations $a_0, a_1, a_2, a_3 \stackrel{\mathrm{iid}}{\sim} \mathrm{Geom}(1/2)$ ($P(a=k) = 2^{-k}$), exact same-$a$ collinear degeneracies occur with universal rational probabilities independent of $q$ and $d$:
$$P(\text{4-collinear}) = \sum_{k=1}^{\infty} 2^{-4k} = \frac{1}{15} = 6.6667\%, \qquad P(\text{3-collinear}) = \sum_{k=1}^{\infty} 4 \cdot 2^{-3k}(1 - 2^{-k}) = \frac{4}{7} - \frac{4}{15} = \frac{32}{105} = 30.4762\%,$$
$$P(\ge\text{3-collinear}) = \frac{1}{15} + \frac{32}{105} = \frac{13}{35} = 37.1429\%. \qquad \square$$

Moreover, in the large-$x_0$ limit ($x_t \approx x_0 \prod_{s<t} \lambda_s$ with $\lambda_t = q/2^{a_t}$), summing over all $12^4 = 20,736$ tuples $(a_0, a_1, a_2, a_3) \in \{1,\dots,12\}^4$ (`99.9024%` of Haar mass) shows **`0.000000%` leading-term ties** for both $q=3$ and $q=5$: the Radon type is **asymptotically $d$-invariant**, separating strictly by $q$ (`q=3`: `(2+2|gen) = 81.43%` vs `q=5`: `(2+2|gen) = 74.55%`)!

**Table 3.1: Exact 4-Step Radon Partition Census (`100,000` Independent 60-Bit Odd Seeds/Map, Exact 256-Bit Products)**

| Ensemble | `(2+2)%` | `(3+1)%` | `3-col%` | `4-col%` | `Degen%` | `(2+2\|gen)%` | Transverse |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **Haar Theory ($q=3$)** | `51.12%` | `11.66%` | `30.476%` | `6.667%` | **`37.143%`** | **`81.428%`** | `0` |
| `3x+1` (60-bit) | `51.234%` | `11.775%` | `30.324%` | `6.667%` | `36.991%` | `81.312%` | `0` |
| `3x-1` (60-bit) | `51.344%` | `11.700%` | `30.346%` | `6.610%` | `36.956%` | `81.442%` | `0` |
| `3x+5` (60-bit) | `51.361%` | `11.383%` | `30.554%` | `6.702%` | `37.256%` | `81.858%` | `0` |
| **Haar Theory ($q=5$)** | `46.80%` | `15.98%` | `30.476%` | `6.667%` | **`37.143%`** | **`74.547%`** | `0` |
| `5x+1` (60-bit) | `46.969%` | `15.855%` | `30.574%` | `6.602%` | `37.176%` | `74.763%` | `0` |
| Uniform Disk (`100k`) | `70.478%` | `29.522%` | `0.000%` | `0.000%` | `0.000%` | `70.478%` | N/A |
| Uniform Square (`100k`) | `69.586%` | `30.414%` | `0.000%` | `0.000%` | `0.000%` | `69.586%` | N/A |

*Sylvester reference (`[R: Sylvester 1865]`): Disk = `1 - 35/(12 pi^2) = 70.448%`, Square = `25/36 = 69.444%`.* Conditioned on general position, `3x+d` 4-step windows are **+11 percentage points MORE convex** than uniform 2D Sylvester clouds, while `5x+1` drops by `-6.7 pp` relative to `3x+d` because $5/2 > 5/4 > 1$ puts two rays above the diagonal instead of one!

### 3.2 Exact Helly–Tukey Centerpoint Depth & The Ghost Centerpoint Phenomenon (`p3_radon_tverberg_helly.c`)

The exact integer $O(K \log K)$ angular-sweep implementation of $D_{\mathrm{Tuk}}(q; P) = K - \max_{\text{open halfspace } H^c \not\ni q} |H^c \cap P|$ was cross-checked against an independent brute-force line-enumeration checker across `601` queries on `50` Collatz and random clouds: **`0` mismatches**.

**Table 3.2: Discrete Max Tukey Depth vs. Certified Rational Helly Centerpoint (`100` clouds/row, `0` failures)**

| Ensemble | $K$ | Mean $D_{\max}^{\mathrm{disc}}/K$ | Discrete $\ge \lceil K/3 \rceil$ | Ghost Centerpoint Rate | Helly Certified (`exact Q^2`) | Mean $D_{\mathrm{cert}}/K$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+1` Phase | 25 | `0.3324` | `41 / 100` | `59%` | `100 / 100` | `0.3680` |
| `3x+1` Phase | 50 | `0.3262` | `35 / 100` | `65%` | `100 / 100` | `0.3542` |
| `3x+1` Phase | 100 | **`0.3098`** | **`9 / 100`** | **`91%`** | `100 / 100` | `0.3452` |
| `3x+1` Time | 25 | `0.3248` | `39 / 100` | `61%` | `100 / 100` | `0.3676` |
| `3x+1` Time | 50 | `0.3002` | `36 / 100` | `64%` | `100 / 100` | `0.3594` |
| `3x+1` Time | 100 | `0.2857` | `24 / 100` | `76%` | `100 / 100` | `0.3561` |
| `5x+1` Esc Phase | 25 | `0.3232` | `25 / 100` | `75%` | `100 / 100` | `0.3640` |
| `5x+1` Esc Phase | 50 | `0.3280` | `53 / 100` | `47%` | `100 / 100` | `0.3468` |
| Uniform $[0,10^6]^2$ | 25 | `0.3588` | `68 / 100` | `32%` | `100 / 100` | `0.3856` |
| Uniform $[0,10^6]^2$ | 50 | `0.3890` | `97 / 100` | `3%` | `100 / 100` | `0.3920` |
| Uniform $[0,10^6]^2$ | 100 | **`0.4129`** | **`100 / 100`** | **`0%`** | `100 / 100` | `0.4129` |

**Discovery — The Ghost Centerpoint Phenomenon:** On uniform 2D clouds, discrete max Tukey depth rises smoothly toward $1/2$ (`0.4129` at $K=100$, `0%` ghost rate). On `3x+1` phase clouds, discrete max Tukey depth **falls below $1/3$** (`0.3098` at $K=100$, **`91%` ghost rate**)! Why? Every point on the $a=1$ boundary ray has Tukey depth $\le \lceil N_{a=1}/2 \rceil \approx K/4$ (a closed halfspace bounded by the $a=1$ line excludes all $a \ge 2$ points!), while every point on $a \ge 2$ is separated from the $50\%$ mass on $a=1$. Thus Helly's guaranteed $\lceil K/3 \rceil$ centerpoint is forced into the **empty angular gap** $y/x \in (3/4, 3/2)$ where no `3x+1` phase point can ever exist!

---

## Part 4: Complete `404`-Cycle (`3x+d`) + `3`-Cycle (`5x+1`) Convex-Geometry Atlas (`p4_404_cycles_convex.c`)

### 4.1 Exact Corpus Recovery & Unconditional Audit (`407 / 407` Certified, `0` Errors)

Exact recovery matches the canonical corpus verbatim:
- **`3x+d` (`|d| <= 299, gcd(d,6)=1, xmin <= 200,000, K >= 2`, primitive):** **`404` cycles**, **`5,943` elements**, `max K = 89`, `max x = 2,277,097`.
- **`5x+1` (`xmin <= 200,000, K >= 2`, primitive):** **`3` cycles**, **`8` elements** (`K=2: xmin=1, xmax=3`; `K=3: xmin=13, xmax=83`; `K=3: xmin=17, xmax=43`).
- Length breakdown across all `407` cycles: `K=2`: `15`, `K=3`: `22`, `K>=3`: `392`, `K>=4`: `370`.

**Table 4.1: Exact Unconditional Theorem Certifications across ALL `407` Real Cycles**

| Exact Invariant / Theorem | Verified Scope | Errors / Violations |
| :--- | :--- | :---: |
| Zero-Area Collinearity Kill (`area2 > 0`) | `392` cycles ($K \ge 3$) | **`0 / 392`** |
| Exact $K=3$ Signed-Area Identity $2A_{\mathrm{signed}} = -\frac{1}{2}\sum (x_{t+1}-x_t)^2$ | `22` cycles ($K = 3$) | **`0 / 22`** |
| Same-$a$ Boundary-GCD Law $\gcd(\|\Delta x\|,\|\Delta y\|) = \|\Delta x\|/2^a$ | All same-$a$ pairs | **`0`** |
| Strict Onion Lower Bound $L_{\mathrm{strict}} \ge \lceil N_{a=1}/2 \rceil$ | `407` cycles (`347/407 = 85.3%` exact equality!) | **`0 / 407`** |
| Primitive Transition Coprimality $\gcd(x_t, x_{t+1}) = 1$ | `5,951` transitions | **`0 / 5,951`** |
| Phase Zonotope $Z_+(C)$ Exact $2K$-Gon (zero parallel collisions) | `407` cycles | **`0 / 407`** |
| Phase Zonotope Pick = Stanley Ehrhart $\|Z_+ \cap \mathbb{Z}^2\| = A + K + 1$ | `407` cycles | **`0 / 407`** |
| Same-$a$ Quadratic Determinant Cancellation | All same-$a$ pairs | **`0`** |
| Time-Step Zonotope $Z_{\mathrm{step}}(C)$ Pick = Stanley Ehrhart (`16/407` collapsed) | `407` cycles | **`0 / 407`** |
| Helly Centerpoint Theorem ($D_{\mathrm{Tuk}}(q^*; C) \ge \lceil K/3 \rceil$) | `370` cycles ($K \ge 4$) | **`0 / 370`** |

### 4.2 Convex-Position Obstruction, Extremes, & Real-Cycle Radon/Tukey Census

**Corollary 4.1 `[P]` (Pigeonhole Convex-Position Obstruction).** If a cycle $C$ has $N_a \ge 3$ points on any single $a$-ray, the middle $N_a - 2$ points lie strictly inside a segment of that ray and cannot be strict extreme vertices of $\operatorname{conv}(P_{\mathrm{phase}}(C))$, forcing $h(C) \le K - (N_a - 2) < K$. $\square$

- **Convex-Position Real Cycles (`h(C) = K`):** Exactly **`54 / 407`** cycles (`K=2: 15/15`, `K=3: 22/22`, `K=4: 13/24`, `K=5: 3/31`, `K=6: 0/22`, `K=7: 1/36`, and **`0 / 315` for all $K \ge 8$**!).
  - **Largest-$K$ Convex-Position Real Cycle:** **`3x+173`, `K=7, S=17, xmin=37, xmax=193`**, elements `[37(a=2), 71(a=1), 193(a=4), 47(a=1), 157(a=2), 161(a=4), 41(a=3)]` — achieving $N_a \le 2$ on every single ray!
- **Pick, Hull, Onion & Zonotope Extremes:**
  - **Lattice-empty ($I=0$) $K \ge 3$ cycles:** **`0 / 392`**; smallest $I = \mathbf{36}$ on `3x-11, K=3, S=4, xmin=19, xmax=29`.
  - **Largest $2A, I, B$ and $|Z_+ \cap \mathbb{Z}^2|$:** all attained on **`3x+29`, `K=41, S=65, xmin=3811, xmax=2277097`** ($2A = 5{,}186{,}106{,}308{,}100$; $I = 2{,}593{,}052{,}775{,}434$; $B = 757{,}234$; $|Z_+ \cap \mathbb{Z}^2| = 73{,}626{,}281{,}395{,}854$).
  - **Smallest $|Z_+ \cap \mathbb{Z}^2|$:** **`11`** on `5x+1, K=2, S=5, xmin=1, xmax=3`.
  - **Largest hull vertex count:** **`h = 8`** across all `407` cycles (first attained on `3x+79, K=20`, tied by `3x+139, K=74` and `3x+277, K=63` — never exceeding `8` even at `K=89`!).
  - **Largest-$K$ Triangle Hull (`h = 3`):** **`3x+257`, `K=16, S=27, xmin=367, xmax=3829`** (all 16 phase points contained inside a 3-vertex triangle!).
  - **Deepest Strict Onion:** **`L_strict = 25`** on **`3x+125`, `K=74, S=118, N_{a=1}=49, xmin=899, xmax=181729`** (hitting $\lceil 49/2 \rceil = 25$ with exact equality!).
  - **Deepest Weak Onion:** **`L_weak = 4`** on **`3x+197`, `K=69, S=141, xmin=5, xmax=4177`** (weak depth never exceeds `4` across the entire 407-cycle corpus!).
  - **Zonotope-to-Hull Ratio $\rho_Z$ ($K \ge 3$):** Max **`149.934`** on `3x+119, K=42, S=75` (a relatively flat cycle without a single runaway spike!); Min **`3.649`** on `3x+43, K=3, S=11`.
  - **Time-Step Zonotope $Z_{\mathrm{step}}$ Collapses:** **`16 / 407`** real cycles have repeated step differences $\Delta_t = x_{t+1}-x_t$ (e.g., `3x+47 K=7`, `3x+73 K=4`, `3x+79 K=20`, `3x+91 K=24`, `3x+121 K=18`), with `0 / 407` Ehrhart errors.
- **Real-Cycle Cyclic 4-Step Radon Census (`5,855` cyclic 4-windows across `370` $K \ge 4$ `3x+d` cycles):**
  - Because cycle balance ($S/K \approx \log_2 3 = 1.585$) elevates the empirical $a=1$ fraction from Haar `50.000%` to **`53.592%`**, collinear degeneracy jumps **`+5.64 pp` above `13/35`**:
    - `(2+2) = 46.029%` | `(3+1) = 11.187%` | `3-col = 35.047%` | `4-col = 7.737%` | **`Degen = 42.784%`** | `(2+2|gen) = 80.448%` | `transverse = 0`.
- **Real-Cycle Helly–Tukey Centerpoint Census (`370` cycles with $K \ge 4$):**
  - Certified Helly Centerpoint $\ge \lceil K/3 \rceil$: **`370 / 370` (`100.0%`)**.
  - Discrete data point achieves $\ge \lceil K/3 \rceil$: `216 / 370` (`58.38%`); **Ghost Centerpoint cycles:** **`154 / 370` (`41.62%`)**!
  - Mean discrete max Tukey depth $D_{\max}^{\mathrm{disc}}/K = \mathbf{0.3390}$.
  - **Deepest absolute discrete Tukey depth:** **`D_max = 26`** (`26/89 = 0.2921`, itself a Ghost Centerpoint!) on the `K=89` record cycle `3x+253, S=162, xmin=13, xmax=117569`.
  - **Highest fractional discrete Tukey depth:** `2/4 = 0.5000` on `3x-49, K=4` (and for $K \ge 10$: **`5/11 = 0.4545`** on `3x+235, K=11, S=25, xmin=11, xmax=539`).

**Table 4.2: Notable Individual Cycles across `3x-1`, `3x+5`, `5x+1`, and Corpus Extremes**

| Map | $K$ | $S$ | $x_{\min}$ | $x_{\max}$ | $h$ | $L_{\mathrm{str}}$ | $L_{\mathrm{wk}}$ | $I$ (Pick) | $\rho_Z$ | $D_{\mathrm{Tuk}}^{\mathrm{disc}}$ | Notable Feature |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| `3x-1` | 2 | 3 | 5 | 7 | 2 | 1 | 1 | `0` | `0.00` | `1/2` | Canonical $K=2$ |
| `3x-1` | 7 | 11 | 17 | 91 | 3 | 3 | 2 | `2,606` | `12.10` | `3/7` | Triangle hull ($h=3$) |
| `3x+5` | 3 | 5 | 23 | 37 | 3 | 1 | 1 | `72` | `16.97` | `1/3` | Convex position |
| `3x+5` | 17 | 27 | 187 | 2,773 | 4 | 6 | 2 | `3,474,533` | `35.48` | `6/17` | Classical `3x+5` |
| `3x+29` | 41 | 65 | 3,811 | 2,277,097 | 6 | 14 | 2 | `2.593e12` | `28.39` | `14/41` | Max $2A, I, B, |Z_+ \cap \mathbb{Z}^2|$ |
| `3x+119` | 42 | 75 | 1 | 6,523 | 5 | 13 | 2 | `17,703,833` | **`149.93`** | `13/42` | Max $\rho_Z$ |
| `3x+125` | 74 | 118 | 899 | 181,729 | 6 | **`25`** | 3 | `1.547e10` | `77.83` | `25/74` | Deepest $L_{\mathrm{strict}}$ ($N_{a=1}=49$) |
| `3x+139` | 74 | 136 | 11 | 4,235 | **`8`** | 17 | 3 | `6,381,375` | `125.25` | `25/74` | Tied max $h=8$ |
| `3x+173` | 7 | 17 | 37 | 193 | **`7`** | 1 | 1 | `17,988` | `13.80` | `1/7` | Largest-$K$ convex position |
| `3x+197` | 69 | 141 | 5 | 4,177 | 7 | 18 | **`4`** | `8,967,679` | `105.83` | `21/69` | Deepest $L_{\mathrm{weak}}$ |
| `3x+253` | 89 | 162 | 13 | 117,569 | 7 | 24 | 3 | `7,386,291,912` | `27.57` | **`26/89`** | Max $K=89$, deepest $D_{\mathrm{Tuk}}$, Ghost |
| `3x+257` | 16 | 27 | 367 | 3,829 | **`3`** | 5 | 2 | `5,779,720` | `31.03` | `5/16` | Largest-$K$ triangle hull |
| `5x+1` | 2 | 5 | 1 | 3 | 2 | 1 | 1 | `0` | `0.00` | `1/2` | Min $|Z_+ \cap \mathbb{Z}^2| = 11$ |
| `5x+1` | 3 | 7 | 13 | 83 | 3 | 1 | 1 | `1,936` | `4.64` | `1/3` | `5x+1` $K=3$ cycle |
| `5x+1` | 3 | 7 | 17 | 43 | 3 | 1 | 1 | `256` | `8.78` | `1/3` | `5x+1` $K=3$ cycle |

---

## Honest Epistemic Barrier `[H]` — Sealing Continent 307 (Test 334)

**`[H]` Barrier Statement:** Discrete and lattice convex geometry of Collatz phase-space clouds yields **exact, clean structural theorems** (`[P]`) that sharply separate Collatz dynamics from uniform 2D point processes (linear $L_{\mathrm{strict}} \ge \lceil N_{a=1}/2 \rceil$ vs. logarithmic $L_{\mathrm{weak}} \le 4$; unconditional primitive $2K$-gon zonotopes with exact Stanley Ehrhart count $\operatorname{Area}(Z_+) + K + 1$; exact `13/35` Ray-Fan Sylvester degeneracy and $q=3$ vs $q=5$ convexity split; `41.6%`–`91%` Ghost Helly–Tukey centerpoints in the forbidden angular gap $(3/4, 3/2)$). However, **every single one of these invariants is structurally $d$-blind** (and in fact depends only on the ray fan $y = (qx+d)/2^a$ and valuation statistics, where the additive shift $d$ enters only as an $O(1/X)$ perturbation). In particular:
1. The **Zero-Area Kill** eliminates constant-$a$ / collinear cycles universally across all $qx+d$ maps (and indeed all real maps for $K \ge 3$), so it cannot distinguish `3x+1` from `3x-1` or `3x+29`.
2. **Pick's invariants $(2A, B, I, h)$, onion depths $(L_{\mathrm{strict}}, L_{\mathrm{weak}})$, $2K$-gon zonotope Ehrhart counts, Radon `13/35` statistics, and Tukey centerpoint depths** are all smoothly realized by all `404` real `3x+d` cycles — including large-$x$ cycles up to $x_{\max} = 2{,}277{,}097$ and $K = 89$ — with zero structural anomaly separating $d = +1$ from general odd $d$ coprime to $6$.
3. Therefore, **2D discrete/lattice convex geometry of phase clouds does NOT furnish a cycle-killing or divergence-killing obstruction for `3x+1`**; any genuine obstruction must couple the exact global divisibility relation $(2^S - 3^K) x_0 = C(\mathbf{a})$ (Baker/transcendence / 2-adic Diophantine rigidity) rather than real-plane convex-hull, zonotope, Radon, or halfspace-depth invariants. Continent 307 (`Test 334`) is cleanly sealed.

---

## Reproducibility & Verification Summary

- **Scripts:** `p1_convex_hull_pick.c`, `p2_zonotopes_minkowski.c`, `p3_radon_tverberg_helly.c`, `p4_404_cycles_convex.c`, orchestrated by `replay.sh`.
- **Compilation:** `gcc -O2 -Wall -Wextra -Werror -std=c11 <src>.c -o <bin> -lm` (`0` warnings, `0` errors).
- **Execution Envelope:** Every binary run under `(ulimit -v 240000 && timeout 12s ./<bin>)`:
  - `p1_convex_hull_pick`: `214 ms` (`exit 0`)
  - `p2_zonotopes_minkowski`: `58 ms` (`exit 0`)
  - `p3_radon_tverberg_helly`: `1,863 ms` (`exit 0`)
  - `p4_404_cycles_convex`: `431 ms` (`exit 0`)
  - Total `replay.sh` wall time (including compilation): **`4,329 ms` (`exit 0`)**.


---

## PART II — Continent 308 (Elimination Filter Test 335)

# Wave 160B-B — Continent 308 (Elimination Filter Test 335)

## Extremal Set Systems & Learning-Theoretic Complexity of Collatz Binary Support Families: VC Dimension & Sauer–Shelah Shattering, Kruskal–Katona Shadow Compression, Erdős–Ko–Rado Intersecting Families & Sunflowers, and Dual VC / Littlestone Dimension

**Domain Status:** 100% virgin continent (`0` prior entries for VC dimension, Sauer–Shelah shattering, Kruskal–Katona shadows, Erdős–Ko–Rado intersecting families, Hilton–Milner non-star families, Erdős–Rado sunflowers, or Littlestone dimension across all 307 prior continents).
**Verification Pipeline:** Four standalone C11 programs (`p1_vc_sauer_shelah.c`, `p2_kruskal_katona.c`, `p3_ekr_sunflowers.c`, `p4_404_cycles_setsystems.c`) orchestrated by `replay.sh`, compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` and executed under `(ulimit -v 240000 && timeout 12s ...)`. Total replay runtime: **`4,198 ms`**, exit code **`0`**.

---

## Executive Summary & Headline Theorems

| Tag | Headline Result | Status / Scope |
|---|---|---|
| `[P]`+`[C]` | **Theorem 1.1 (Terras Dyadic VC = Littlestone Equality):** For every odd $q, d$ and $1 \le r \le n$, $\mathrm{VC}(\mathcal{H}_{n, 2^r}) = \mathrm{Ldim}(\mathcal{H}_{n, 2^r}) = r$ (all seeds $x \in [0, 2^r)$) and $\mathrm{VC}(\mathcal{H}^{\mathrm{odd}}_{n, 2^{r+1}}) = \mathrm{Ldim}(\mathcal{H}^{\mathrm{odd}}_{n, 2^{r+1}}) = r$ ($r \le n-1$), beating uniform random subsets of identical size by $+1$ to $+2$ in VC dimension. | Proven algebraically + certified for $n \in \{8,10,12\}$, $M \le 1024$ across `3x+1`, `3x-1`, `3x+5`, `5x+1`. |
| `[P]`+`[C]` | **Theorem 1.2 (Coordinate-Locking & Unique-Shattering Rigidity):** On `3x+1`, EVERY prefix coordinate $k \in \{0,\dots,r-1\}$ has an explicit Hamming-distance-1 parity-collision witness in $[0, 2^r)$ for all $r \ge 4$ (`(1,4)`, `(2,8)`, and `(2^{k-2}, 5\cdot 2^{k-2})`), forcing $\mathrm{Shat}_r(\mathcal{H}_{n, 2^r}^{(3,1)}) = \mathbf{1}$ **uniquely for all $n \ge r \ge 4$ (even $n = \infty$)**! Exact analogues hold on `3x-1` ($r \ge 4$: `(2^k, 2^{k+1})` and `(5\cdot 2^{k-3}, 13\cdot 2^{k-3})`), `3x+5` ($r \ge 5$: scaling `(3,19)`), and `5x+1` ($r \ge 5$: scaling `(3,19)`, whereas `5x+1` at $r=4$ has $\mathrm{Shat}_4 = 2$). | Proven for all $n \ge r$ + exact exhaustive certification in `p1_vc_sauer_shelah.c`. |
| `[C]` | **Learning-Theoretic Phase Separation ($\mathrm{Ldim}$ vs. $\mathrm{VC}$):** Every tested Terras parity class (including non-dyadic $M \in \{10,12,20,24,48,96,192,384\}$) has $\mathrm{Ldim} - \mathrm{VC} = 0$, whereas **`68.35%` (`1,708 / 2,499`)** of odd `3x+1` orbit binary-support systems $\mathcal{F}(x_0)$ ($3 \le x_0 \le 4999$) and **`36.12%` (`147 / 407`)** of real cycles exhibit strict online-vs-PAC separation $\mathrm{Ldim} > \mathrm{VC}$ (reaching `gap = 2` on 5 `3x+1` orbits and uniquely on the $K=74$ `3x+139` cycle). | Exact certification in `p1_vc_sauer_shelah.c` & `p4_404_cycles_setsystems.c`. |
| `[R]`+`[P]` | **Refutation 2.1 & Preimage Shadow Duality:** The "EKR star compresses shadow toward Kruskal–Katona `1.000`" hypothesis is **REFUTED**. Every EKR star $\mathcal{S}_{m,k} = \{A \in \binom{[m]}{k} : 0 \in A\}$ achieves **100% shadow saturation** $|\partial \mathcal{S}_{m,k}| = \binom{m}{k-1}$ (strictly *above* matched uniform random families!). Conversely, the **complement star** $\binom{[m]\setminus\{0\}}{k}$ is an **exact Kruskal–Katona extremizer** (`ratio = 1.0000` on `12/12` slices). Residue flips mod 4 invert upward/downward roles between `{3x+1, 3x+5}` and `{3x-1, 5x+1}`. | Proven algebraically + certified on $m \in \{10,12,14\}, k \in \{3,4,5,6\}$ in `p2_kruskal_katona.c`. |
| `[P]`+`[C]` | **Theorem 2.2 (Mod-3 Bipartite Shadow Compression of `3x+d` Upward Images):** On `3x+1`, `3x-1`, `3x+5`, every $a=1$ upward image satisfies $\widetilde{y} \equiv c_d \pmod 3$, locking $|A \cap E| \pmod 3$ on the even/odd coordinate bipartition $[2h] = E \sqcup O$ and **algebraically forbidding a full third (up to `53.8%` at $k=3$) of the lower shadow** $\binom{[m]}{k-1}$ (`-35%` to `-50%` below matched random; e.g., `3x-1`/`3x+5` at $m=14, k=3$: $|\mathcal{I}^+| = 2\binom{7}{3} = 70$, $|\partial \mathcal{I}^+| = 2\binom{7}{2} = 42$, ratio `1.2353` vs random `2.4853`). On `5x+1`, period-4 residues $2^j \pmod 5$ break this bipartition (`2.6661` vs random `2.9238`). | Proven algebraically + certified to exact integers in `p2_kruskal_katona.c`. |
| `[P]`+`[C]` | **Theorem 3.1 (11 Zero-Float Karp Single-Bit EKR/Complement-Star Kills + 4-State Mod-16 Lyapunov Proof + Gate-0 `3x+1` Kill):** Across 64 `(map, bit j in 1..8, val in {0,1})` families, zero-float Tarjan+Karp+exact-bigint ($2^P > q^Q$) certifies **11 density-50% single-bit kills**: `3x+1` complement stars $\overline{\mathcal{S}}_j$ at **`j = 1` (`2/1`), `j = 3` (`2/1`, elementary 4-state mod-16 Lyapunov proof!), `j = 5` (`5/3`), `j = 6` (`21/13`)**; by exact 2-adic negation duality $\mathrm{bit}_j(-x) = 1 - \mathrm{bit}_j(x)$, identical kills on `3x-1` EKR stars $\mathcal{S}_1, \mathcal{S}_3, \mathcal{S}_5, \mathcal{S}_6$; plus `3x+5` complement stars $\overline{\mathcal{S}}_1$ (`2/1`), $\overline{\mathcal{S}}_3$ (`7/4`), $\overline{\mathcal{S}}_7$ (`29/18`). Combined with small-seed exhaustion up to $X_{\text{crit}} = d/(2^{P/Q}-3) \le 15.64$, **every nontrivial `3x+1` cycle and every divergent `3x+1` trajectory MUST set bits `1`, `3`, `5`, AND `6`**. | Zero-float certified in `p3_ekr_sunflowers.c`, cross-checked with `0` violations against all 407 real cycles in `p4_404_cycles_setsystems.c`. |
| `[C]` | **404-Cycle (`3x+d`) + 3 (`5x+1`)-Cycle Extremal Atlas:** Max cycle $\mathrm{VC} = 5$ (8 cycles), max $\mathrm{Ldim} = 6$ (7 cycles); **`107/407` (`26.29%`)** cycles are EKR intersecting — splitting cleanly into **`35` star-intersecting** and **`72` genuine Hilton–Milner non-star intersecting** (record `K = 24` on `3x-131`); **`91/407` (`22.36%`)** are full all-pairs Sperner antichains (record `K = 19` on `3x-193`); **`168/392` (`42.86%`)** cycles with $K \ge 3$ are completely 3-sunflower-free (record `K = 24` on `3x-131`); and **`3/798`** per-cycle uniform slices achieve exact Kruskal–Katona optimality (`ratio = 1.0000`). | Exact exhaustive census in `p4_404_cycles_setsystems.c`. |

---

## Part 1: Exact VC Dimension, Sauer–Shelah Shattering, Dual VC, & Littlestone Dimension (`p1_vc_sauer_shelah.c`)

For compressed Collatz dynamics $C_{q,d}(x) = x/2$ (even) or $(qx+d)/2$ (odd), identify each parity vector $v^{(n)}(x) \in \{0,1\}^n$ with its support $\{i < n : v_i(x) = 1\}$. Let $\mathcal{H}_{n,M} = \{v^{(n)}(x) : 0 \le x < M\}$ and $\mathcal{H}^{\mathrm{odd}}_{n,M} = \{v^{(n)}(x) : 1 \le x \le M \text{ odd}\}$.

### 1.1 Exact Terras Dyadic VC & Littlestone Equality (`[P]`+`[C]`)

**Theorem 1.1 (`[P]`):** For any odd $q, d$ and any integers $1 \le r \le n$:
1. $|\mathcal{H}_{n, 2^r}| = 2^r$, and $\mathrm{VC}(\mathcal{H}_{n, 2^r}) = \mathrm{Ldim}(\mathcal{H}_{n, 2^r}) = r$.
2. For $1 \le r \le n - 1$, $|\mathcal{H}^{\mathrm{odd}}_{n, 2^{r+1}}| = 2^r$, and $\mathrm{VC}(\mathcal{H}^{\mathrm{odd}}_{n, 2^{r+1}}) = \mathrm{Ldim}(\mathcal{H}^{\mathrm{odd}}_{n, 2^{r+1}}) = r$.

*Proof:* By Terras's bijection $Q_r : \mathbb{Z}/2^r\mathbb{Z} \xrightarrow{\sim} \mathbb{F}_2^r$ (valid for all odd $q, d$ by induction on $r$, since $C^t(x+2^r) - C^t(x) \equiv q^{k_t} 2^{r-t} \pmod{2^{r+1-t}}$ flips parity precisely at $t=r$), the prefix $\{0,\dots,r-1\}$ is shattered by $\mathcal{H}_{n, 2^r}$, giving $\mathrm{VC} \ge r$. For every concept class $\mathcal{H}$, $\mathrm{VC}(\mathcal{H}) \le \mathrm{Ldim}(\mathcal{H}) \le \lfloor \log_2 |\mathcal{H}| \rfloor = r$, forcing equality throughout. For odd seeds $x = 2y+1$ ($0 \le y < 2^r$), $C(x) = qy + (q+d)/2$ runs over a complete residue system mod $2^r$, so $\{1,\dots,r\}$ is shattered while $|\mathcal{H}^{\mathrm{odd}}_{n, 2^{r+1}}| = 2^r$. $\square$

### 1.2 Coordinate-Locking & Unique-Shattering Rigidity (`[P]`+`[C]`)

Does Terras $Q_n$ shatter many $r$-subsets of $[n]$, or does 2-adic structure kill shattering off the prefix? The answer is **extreme rigidity**: for all sufficiently large $r$, **exactly ONE** $r$-subset is shattered out of $\binom{n}{r}$, even as $n \to \infty$!

**Theorem 1.2 (Coordinate-Locking Rigidity `[P]`):**
Suppose $\mathcal{H}_{n, 2^r}$ contains, for a coordinate $k \in \{0,\dots,r-1\}$, a **Hamming-distance-1 witness pair** $(x, y) \in [0, 2^r)^2$ whose full parity vectors $v^{(\infty)}(x), v^{(\infty)}(y)$ agree at EVERY coordinate $i \neq k$ and differ at $i = k$. Then EVERY shattered $r$-subset $S \subseteq \{0,\dots,n-1\}$ MUST contain $k$ (otherwise $\pi_S(x) = \pi_S(y)$, forcing $|\pi_S([0, 2^r))| \le 2^r - 1 < 2^r$). If every $k \in \{0,\dots,r-1\}$ is locked, then $S = \{0,\dots,r-1\}$ uniquely, so $\mathrm{Shat}_r(\mathcal{H}_{n, 2^r}) = \mathbf{1}$ for **every $n \ge r$**!

Explicit infinite witness families certified by exact parity computation (`p1_vc_sauer_shelah.c` Section `1A.5`):
- **`3x+1` (ALL $r \ge 4$, ALL $n \ge r$):**
  - $k = 0$: $(1, 4)$ ($1 \to 2 \leftarrow 4$, $4 < 2^4$),
  - $k = 1$: $(2, 8)$ ($2 \to 1 \to 2 \leftarrow 4 \leftarrow 8$, $8 < 2^4$),
  - $k \in \{2, \dots, r-1\}$: $(2^{k-2}, 5 \cdot 2^{k-2})$, since $1 \to 2 \to 1 \to 2$ (`1,0,1,0...`) and $5 \to 8 \to 4 \to 2$ (`1,0,0,0...`) collide at step $3$ and $5 \cdot 2^{r-3} = \frac{5}{8} 2^r < 2^r$!
  Hence **$\mathrm{Shat}_r(\mathcal{H}_{n, 2^r}^{(3,1)}) = 1$ unconditionally for all $n \ge r \ge 4$** (and also verified `= 1` at $r = 3$, $n \in \{8,10,12\}$).
- **`3x-1` (ALL $r \ge 4$, ALL $n \ge r$):**
  - $k \in \{0, \dots, r-2\}$: $(2^k, 2^{k+1})$ (from $1 \to 1 \leftarrow 2$),
  - $k \in \{3, \dots, r-1\}$: $(5 \cdot 2^{k-3}, 13 \cdot 2^{k-3})$, since $5 \to 7 \to 10 \to 5 \to 7$ (`1,1,0,1,...`) and $13 \to 19 \to 28 \to 14 \to 7$ (`1,1,0,0,...`) collide at $7$ on step $4$ and $13 \cdot 2^{r-4} = \frac{13}{16} 2^r < 2^r$!
  Hence **$\mathrm{Shat}_r(\mathcal{H}_{n, 2^r}^{(3,-1)}) = 1$ unconditionally for all $n \ge r \ge 4$**.
- **`3x+5` (ALL $r \ge 5$, ALL $n \ge r$):**
  - $k \in \{0,1,2,3\}$: $(1,8), (2,16), (5,25), (7,31) \subset [0, 32)$,
  - $k \in \{4, \dots, r-1\}$: $(3 \cdot 2^{k-4}, 19 \cdot 2^{k-4})$ ($3 \to 7 \to 13 \to 22 \to 11 \to 19$ vs $19 \to 31 \to 49 \to 76 \to 38 \to 19$, collision at $19$ on step $5$, and $\frac{19}{32} < 1$)!
- **`5x+1` (Exact Sharp Threshold at $r = 4$ vs $r \ge 5$):**
  - At $r = 4$ ($M = 16$), only bits `0:(1,6)` and `1:(2,12)` are locked, and **`5x+1` uniquely breaks rigidity with $\mathrm{Shat}_4 = 2$** at all $n \in \{8,10,12\}$!
  - For $r \ge 5$, scaling `(3,19)` ($3 \to 8 \to 4 \to 2 \to 1 \to 3$ vs $19 \to 48 \to 24 \to 12 \to 6 \to 3$, differing only at bit $4$) locks every $k \ge 4$, and `(2^k, 6 \cdot 2^k)` locks $k \le r - 3$, restoring $\mathrm{Shat}_r = 1$ for all $r \ge 5$!

**Exact Mod-3 Obstruction on Odd Seeds (`[P]`):** For odd seeds on `3x+1`, NO pair of odd integers $(x, y) \in \mathbb{Z}^2$ can EVER have infinite parity vectors differing exclusively at bit $1$: if $C(x) = u$ (odd) and $C(y) = w$ (even) share all future bits $i \ge 2$, then by Terras injectivity on $\mathbb{Z}_2$, $(3u+1)/2 = w/2 \implies w = 3u+1$, so $3y+1 = 2w = 6u+2 \implies 3y \equiv 1 \pmod 3$, impossible! Yet for $M = 2^{r+1} \ge 32$ ($r \ge 4$), $\mathrm{Shat}_r(\mathcal{H}^{\mathrm{odd}}_{n, M})$ still collapses to `1` (because non-Hamming-1 global parity obstructions eliminate alternative $r$-subsets; at $M = 16, r = 3$, $\mathrm{Shat}_3 = 2$ on `3x+1`, `3x+5`, `5x+1` vs `1` on `3x-1`).

### 1.3 Selected Exact Certification Table (`n = 12`, All-Integer $\mathcal{H}_{12, 2^r}$ vs. Random)

| Map | $M = 2^r$ | $\mathrm{VC}$ | $\mathrm{Ldim}$ | $\mathrm{VC}^*$ | $\mathrm{Shat}_r$ | $\Phi_d(12)$ | $|\mathcal{H}|/\Phi_d$ | Rand(20) $\overline{\mathrm{VC}}$ | Rand(20) $\overline{\mathrm{Shat}}_r$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | 16 | 4 | 4 | 3 | **1** | 794 | 0.0202 | 3.00 | 0.00 |
| `3x-1` | 16 | 4 | 4 | 2 | **1** | 794 | 0.0202 | 3.00 | 0.00 |
| `3x+5` | 16 | 4 | 4 | 3 | **1** | 794 | 0.0202 | 3.00 | 0.00 |
| `5x+1` | 16 | 4 | 4 | 3 | **2** | 794 | 0.0202 | 3.00 | 0.00 |
| All 4 maps | 32 | 5 | 5 | 3 | **1** | 1,586 | 0.0202 | 4.00 | 0.00 |
| All 4 maps | 64 | 6 | 6 | 3 | **1** | 2,510 | 0.0255 | 4.95 | 0.00 |
| All 4 maps | 128 | 7 | 7 | 3 | **1** | 3,302 | 0.0388 | 5.05 | 0.00 |
| All 4 maps | 256 | 8 | 8 | 3 | **1** | 3,797 | 0.0674 | 6.00 | 0.00 |
| All 4 maps | 512 | 9 | 9 | 3 | **1** | 4,017 | 0.1275 | 7.00 | 0.00 |
| All 4 maps | 1024 | 10 | 10 | 3 | **1** | 4,083 | 0.2508 | 8.00 | 0.00 |

- **Sauer–Shelah tightness:** Terras classes are far from Sauer–Shelah maximum (`|H|/Phi` as low as `0.0202` at $M=16, n=12$, reaching `1.0000` only at full saturation $r = n$) precisely because shattering is concentrated onto the single prefix $\{0,\dots,r-1\}$.
- **Dual VC Dimension $\mathrm{VC}^*$:** Saturates the theoretical ceiling $\lfloor \log_2 n \rfloor = 3$ for $n \in \{8, 10, 12\}$ by $M = 64$ across all 4 maps (already at $M = 16$ for `3x+1` and `5x+1`).
- **Non-dyadic Terras classes** ($M \in \{10,12,20,24,48,96,192,384\}$ at $n=12$): $\mathrm{Ldim} - \mathrm{VC} = \mathbf{0}$ identically on all 32 `(map, M)` cases; for $M = 3 \cdot 2^{r-1} \in \{48,96,192,384\}$, $\mathrm{Shat}_r = \mathbf{2}$ universally across all 4 maps.

### 1.4 Collatz Orbit Binary-Support Set Systems $\mathcal{F}(x_0)$ (`[C]`)

Stripping the trivial odd bit `0` via $\widetilde{x}_t = (x_t - 1)/2$ on `3x+1`:
- **Landmark orbits:**
  - $x_0 = 27$: $|\mathcal{F}| = 42$ (11 bits), $\mathrm{VC} = 4$, $\mathrm{Ldim} = 5$, $\mathrm{VC}^* = 3$, $\mathrm{Shat}_4 = 14$, $|\mathcal{F}|/\Phi_4(11) = 0.0747$, $\mathrm{Ldim} - \mathrm{VC} = +1$.
  - $x_0 = 703$: $|\mathcal{F}| = 63$ (16 bits), $\mathrm{VC} = 5$, $\mathrm{Ldim} = 5$, $\mathrm{VC}^* = 3$, $\mathrm{Shat}_5 = 1$.
  - $x_0 = 77031$: $|\mathcal{F}| = 130$ (22 bits), $\mathrm{VC} = 5$, $\mathrm{Ldim} = 6$, $\mathrm{Shat}_5 = 966$, $\mathrm{Ldim} - \mathrm{VC} = +1$.
  - $x_0 = 837799$: $|\mathcal{F}| = 196$ (29 bits), $\mathrm{VC} = 6$, $\mathrm{Ldim} = 7$, $\mathrm{Shat}_6 = 42$, $\mathrm{Ldim} - \mathrm{VC} = +1$.
- **Census of all `2,499` odd `3x+1` orbits ($3 \le x_0 \le 4999$):**
  - Tight $\mathrm{VC} = \lfloor \log_2 |\mathcal{F}| \rfloor$: `587 / 2,499` (`23.49%`).
  - **Strict online-vs-PAC separation $\mathrm{Ldim} > \mathrm{VC}$:** **`1,708 / 2,499` (`68.35%`)**, with `1,703` orbits at `gap = 1` and **`5` orbits at `gap = 2`** (first at $x_0 = 1939$).
  - Histogram: `VC = 1:32, 2:420, 3:862, 4:1123, 5:62`; `Ldim = 1:22, 2:174, 3:634, 4:672, 5:969, 6:28` (max $\mathrm{VC}=5$ at $x_0=703$, max $\mathrm{Ldim}=6$ at $x_0=1665$).

---

## Part 2: Exact Kruskal–Katona Shadow Compression on Uniform Collatz Slices (`p2_kruskal_katona.c`)

Working on stripped binary supports $\widetilde{x} = (x-1)/2 \in [0, 2^m)$ of uniform Hamming weight $k = s_2(\widetilde{x}) = s_2(x) - 1$ for $m \in \{10, 12, 14\}$ and $k \in \{3, 4, 5, 6\}$, we compute exact lower shadows $|\partial \mathcal{F}|$ and exact $k$-cascade Kruskal–Katona lower bounds $\partial_k(|\mathcal{F}|)$.

### 2.1 Exact Refutation of EKR Star-Compression & Preimage Shadow Duality (`[R]`+`[P]`+`[C]`)

**Refutation 2.1 (`[R]`+`[P]`):** The hypothesis that enforcing $a(x) = 1$ ($x \equiv 3 \pmod 4$, i.e. $0 \in \operatorname{supp}_2(\widetilde{x})$ on `3x+1`/`3x+5`, forming an EKR star) compresses the shadow ratio $|\partial \mathcal{F}| / \partial_k(|\mathcal{F}|)$ toward `1.000` is **FALSE** — it has the **exact opposite sign**!

**Theorem 2.1 (EKR-Star Anti-Compression vs. Complement-Star Extremality `[P]`):**
For every $2 \le k \le m - 1$:
1. The **EKR star** $\mathcal{S}_{m,k} = \{A \in \binom{[m]}{k} : 0 \in A\}$ has $|\mathcal{S}_{m,k}| = \binom{m-1}{k-1}$ and lower shadow
   $$\partial \mathcal{S}_{m,k} = \binom{[m]\setminus\{0\}}{k-1} \sqcup \left\{\{0\} \cup B : B \in \binom{[m]\setminus\{0\}}{k-2}\right\} = \binom{[m]}{k-1},$$
   achieving **100% shadow saturation** $|\partial \mathcal{S}_{m,k}| = \binom{m}{k-1}$ — the absolute maximum possible over $[m]$ and **strictly larger** than matched uniform random $k$-set families on every slice (`12/12` certified).
2. The **complement star** $\overline{\mathcal{S}}_{m,k} = \binom{[m]\setminus\{0\}}{k}$ has $|\overline{\mathcal{S}}_{m,k}| = \binom{m-1}{k}$ (a single-term $k$-cascade!) and exact shadow $\partial \overline{\mathcal{S}}_{m,k} = \binom{[m]\setminus\{0\}}{k-1}$ of size $\binom{m-1}{k-1} = \partial_k(|\overline{\mathcal{S}}_{m,k}|)$, achieving **exact Kruskal–Katona optimality (`ratio = 1.0000`)** on `12/12` slices!
3. **Map-Class Duality:** Because $a(x) = 1 \iff x \equiv 3 \pmod 4$ on `{3x+1, 3x+5}` versus $a(x) = 1 \iff x \equiv 1 \pmod 4$ on `{3x-1, 5x+1}`, the roles invert completely: on `3x+1` and `3x+5`, *downward* preimages ($a \ge 2$) are exact Kruskal–Katona extremizers (`1.0000`) while *upward* preimages ($a = 1$) saturate the shadow (`1.7143` at $m=10,k=4$ vs random `1.6679`); on `3x-1` and `5x+1`, *upward* preimages ($a = 1$) hit exact `1.0000` while *downward* preimages ($a \ge 2$) saturate the shadow (`1.7143`)!

| $(m, k)$ | $\binom{m}{k-1}$ | EKR Star $|\mathcal{S}|$ | $|\partial \mathcal{S}|$ | $\partial_k(|\mathcal{S}|)$ | Star Ratio | Rand(20) Ratio | Comp Star $|\overline{\mathcal{S}}|$ | $|\partial \overline{\mathcal{S}}|$ | Comp Ratio |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $(10, 3)$ | 45 | 36 | **45** | 23 | **1.9565** | 1.8674 | 84 | 36 | **1.0000** |
| $(10, 4)$ | 120 | 84 | **120** | 70 | **1.7143** | 1.6679 | 126 | 84 | **1.0000** |
| $(12, 3)$ | 66 | 55 | **66** | 28 | **2.3571** | 2.2482 | 165 | 55 | **1.0000** |
| $(12, 5)$ | 495 | 330 | **495** | 276 | **1.7935** | 1.7712 | 462 | 330 | **1.0000** |
| $(14, 3)$ | 91 | 78 | **91** | 36 | **2.5278** | 2.3889 | 286 | 78 | **1.0000** |
| $(14, 6)$ | 2002 | 1287 | **2002** | 1083 | **1.8486** | 1.8361 | 1716 | 1287 | **1.0000** |

### 2.2 Theorem 2.2: Mod-3 Bipartite Shadow Compression of `3x+d` Upward Images (`[P]`+`[C]`)

While the *preimage* $a=1$ family anti-compresses on `3x+1`, the **upward-step IMAGE family** $\mathcal{I}^+_{m,k} = \{\widetilde{y} \in \binom{[m]}{k} : \exists x < 2^{m+1}\text{ odd}, a(x)=1, T(x)=y\}$ exhibits **massive genuine Kruskal–Katona compression (`-35%` to `-50%` below matched random)** across ALL THREE $3x+d$ maps — and virtually none on `5x+1`!

**Theorem 2.2 (`[P]`):** For any $3x+d$ map ($3 \nmid d$) on even bit-width $m = 2h$, every $a = 1$ image $y = (3x+d)/2$ satisfies a fixed congruence $\widetilde{y} \equiv c_d \pmod 3$ ($c_1 = 2$; $c_{-1} = c_5 = 0$, making $\mathcal{I}^+_{m,k}$ set-theoretically identical on `3x-1` and `3x+5` for all $k \ge 3$). Since $2^j \equiv (-1)^j \pmod 3$, partitioning $[2h] = E \sqcup O$ ($|E|=|O|=h$) gives
$$|A \cap E| - |A \cap O| = 2|A \cap E| - k \equiv c_d \pmod 3 \quad \forall A \in \mathcal{I}^+_{2h, k}.$$
Deleting any single bit changes $|A \cap E|$ by $0$ or $-1$, so **every $(k-1)$-subset in the third residue class $|B \cap E| \equiv (k+c_d)\cdot 2^{-1} + 1 \pmod 3$ is algebraically forbidden from $\partial \mathcal{I}^+_{2h, k}$**. In particular, for $k = 3$:
- On `3x-1` and `3x+5` ($c_d = 0$): $|\mathcal{I}^+_{2h, 3}| = 2\binom{h}{3}$ and $|\partial \mathcal{I}^+_{2h, 3}| = 2\binom{h}{2}$ (zero mixed-parity pairs; exact formula matches $h=7 \implies 70, 42$; $h=6 \implies 40, 30$; $h=5 \implies 20, 20$!).
- On `3x+1` ($c_1 = 2$): $|\mathcal{I}^+_{2h, 3}| = h\binom{h}{2}$ and $|\partial \mathcal{I}^+_{2h, 3}| = h^2 + \binom{h}{2}$ (zero even-even pairs; exact formula matches $h=7 \implies 147, 70$; $h=6 \implies 90, 51$; $h=5 \implies 50, 35$!).
- On `5x+1`: $2^j \pmod 5$ cycles over all four nonzero residues $\{1,2,4,3\}$, so deleting one bit leaves only one residue mod 5 unreachable instead of 1/3–1/2 of the lower slice.

| Map | $(m, k)$ | Full Image $|\mathcal{F}|$ | $|\partial \mathcal{F}|$ | Ratio (Rand) | $\Delta(\mathcal{F}-\text{Rand})$ | Upward Image $|\mathcal{I}^+|$ | $|\partial \mathcal{I}^+|$ | $\partial_k(|\mathcal{I}^+|)$ | $\mathcal{I}^+$ Ratio | Rand Ratio |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | $(14,3)$ | 217 | 91 | 1.3788 (1.3788) | `+0.00%` | **147** | **70** | 53 | **1.3208** | 1.7151 |
| `3x-1` | $(14,3)$ | 211 | 90 | 1.3636 (1.3788) | `-1.10%` | **70** | **42** | 34 | **1.2353** | 2.4853 |
| `3x+5` | $(14,3)$ | 211 | 90 | 1.3636 (1.3788) | `-1.10%` | **70** | **42** | 34 | **1.2353** | 2.4779 |
| `5x+1` | $(14,3)$ | 265 | 91 | 1.1974 (1.1974) | `+0.00%` | 79 | 76 | 36 | 2.1111 | 2.3875 |
| `3x+1` | $(14,4)$ | 685 | 358 | 1.2650 (1.2862) | `-1.65%` | 280 | 217 | 154 | **1.4091** | 2.3023 |
| `3x+1` | $(14,6)$ | 1896 | 1912 | 1.3069 (1.3683) | **`-4.48%`** | 882 | 1246 | 782 | **1.5934** | 2.4506 |
| `3x-1` | $(14,6)$ | 1986 | 1962 | 1.2882 (1.3145) | `-2.00%` | 1239 | 1512 | 1057 | **1.4305** | 1.8789 |
| `5x+1` | $(14,6)$ | 1870 | 2001 | 1.3838 (1.3841) | `-0.02%` | 583 | 1565 | 587 | 2.6661 | 2.9238 |

On the full image $\mathcal{F}_{m,k}$, removing multiples of $3$ (plus top-quarter $1 \pmod 3$ preimage cutoff on `3x+1`) produces mild shadow compression (`-4.48%` at $(14,6)$, `-8.84%` at $(10,6)$ on `3x+1`, and `-6.53%` at $(10,5)$ on `3x+5`), whereas `5x+1` stays within `0.3%` of random on almost every slice.

---

## Part 3: Zero-Float Karp EKR-Star Bit-Kill Verifier, Hilton–Milner Trajectories, & Erdős–Rado Sunflowers (`p3_ekr_sunflowers.c`)

### 3.1 Exact Zero-Float Karp Mean-Cycle Audit on All 64 Single-Bit Star / Complement-Star Families (`[P]`+`[C]`)

For each map $T_{q,d}$, each bit $j \in \{1,\dots,8\}$, and each value $b \in \{0, 1\}$, we construct the exact 2-adic transition automaton on odd residues modulo $2^N$ ($N = \max(j+3, 10)$, also verified invariant up to $N = 12$), decompose into strongly connected components via Tarjan's algorithm, compute the exact rational minimum cycle mean $\mu^* = P/Q$ via integer-only Karp DP, and verify $2^P > q^Q$ using exact multi-limb integer arithmetic (**zero floating-point operations**).

**Theorem 3.1 (11 Zero-Float Single-Bit Karp Kills & 2-Adic Negation Duality `[P]`+`[C]`):**
1. **Exact 2-Adic Negation Duality (`[P]`):** For every odd $x \in \mathbb{Z}_2$, $-x = (\sim x) + 1$ carries no bit past bit `0`, so $\mathrm{bit}_j(-x) = 1 - \mathrm{bit}_j(x)$ for **every $j \ge 1$**. Since $T_{3,-1}(-x) = -T_{3,+1}(x)$ preserves valuations $a(x)$ identically, $\overline{\mathcal{S}}_j^{(3,1)} \cong \mathcal{S}_j^{(3,-1)}$ as weighted directed graphs for every $j \ge 1$.
2. **Exact Positive-Cycle Threshold (`[P]`):** On any positive cycle $C$ of $T_{q,d}$, $\prod_{x \in C} 2^{a(x)} = \prod_{x \in C}(q + d/x) \le (q + d/x_{\min})^{|C|}$. Hence a zero-float Karp certificate $\mu^* = P/Q > \log_2 q$ **unconditionally kills ALL divergent trajectories** AND **kills ALL positive cycles with $x_{\min} > X_{\text{crit}} := \max\!\left(0,\, \frac{d}{2^{P/Q} - q}\right)$**!
3. **11 Certified Density-50% Kills (out of 64 single-bit families):**

| Map | Family (50% density) | Exact $\mu^* = P/Q$ | Zero-Float Inequality | $X_{\text{crit}}$ | Unconditional Positive-Integer Scope |
|---|---|---:|---|---:|---|
| `3x+1` | $\overline{\mathcal{S}}_1$ ($\mathrm{bit}_1=0$) | `2/1` (`2.00000`) | $2^2 = 4 > 3 = 3^1$ | `1.00` | **ALL nontrivial cycles ($x_{\min} \ge 3$) & ALL divergent orbits** |
| `3x+1` | $\overline{\mathcal{S}}_3$ ($\mathrm{bit}_3=0$) | **`2/1` (`2.00000`)** | $2^2 = 4 > 3 = 3^1$ | `1.00` | **ALL nontrivial cycles ($x_{\min} \ge 3$) & ALL divergent orbits** |
| `3x+1` | $\overline{\mathcal{S}}_5$ ($\mathrm{bit}_5=0$) | **`5/3` (`1.66667`)** | $2^5 = 32 > 27 = 3^3$ | `5.72` | Exhaustive check $x_0 \in \{3,5\} \to 1 \implies$ **ALL nontrivial cycles & ALL divergent orbits** |
| `3x+1` | $\overline{\mathcal{S}}_6$ ($\mathrm{bit}_6=0$) | **`21/13` (`1.61538`)** | $2^{21} = 2{,}097{,}152 > 1{,}594{,}323 = 3^{13}$ | `15.64` | Exhaustive check $x_0 \in \{3,5,\dots,15\} \to 1 \implies$ **ALL nontrivial cycles & ALL divergent orbits** |
| `3x-1` | $\mathcal{S}_1, \mathcal{S}_3, \mathcal{S}_5, \mathcal{S}_6$ ($\mathrm{bit}_j=1$) | `2/1, 2/1, 5/3, 21/13` | Identical via $x \mapsto -x$ | `0.00` | **$d < 0 \implies$ ALL positive cycles & ALL divergent orbits** |
| `3x+5` | $\overline{\mathcal{S}}_1$ ($\mathrm{bit}_1=0$) | `2/1` (`2.00000`) | $4 > 3$ | `5.00` | ALL divergent orbits & ALL cycles with $x_{\min} > 5$ |
| `3x+5` | $\overline{\mathcal{S}}_3$ ($\mathrm{bit}_3=0$) | **`7/4` (`1.75000`)** | $2^7 = 128 > 81 = 3^4$ | `13.75` | ALL divergent orbits & ALL cycles with $x_{\min} > 13.75$ |
| `3x+5` | $\overline{\mathcal{S}}_7$ ($\mathrm{bit}_7=0$) | **`29/18` (`1.61111`)** | $2^{29} = 536{,}870{,}912 > 387{,}420{,}489 = 3^{18}$ | `91.12` | ALL divergent orbits & ALL cycles with $x_{\min} > 91.12$ *(sharp: real `3x+5` cycles `{19,31,49}` & `{23,37,29}` have $x_{\min} < 91.12$ and exact mean $5/3 = 1.6667 > 29/18$!)* |

**Elementary 4-State Mod-16 Lyapunov Proof of the `3x+1` Bit-3 Kill (`[P]`):**
On $\overline{\mathcal{S}}_3 = \{1, 3, 5, 7\} \pmod{16}$, set $\Phi(1) = \Phi(5) = 0$, $\Phi(3) = -1$, $\Phi(7) = -2$. Every internal transition $x \to y$ satisfies $a(x) + \Phi(y) - \Phi(x) \ge 2$:
- $x \equiv 1 \pmod{16}$: $a=2$, $y \equiv 1 \pmod 4 \implies y \in \{1,5\} \pmod{16}$, so $2 + 0 - 0 = 2$;
- $x \equiv 5 \pmod{16}$: $a \ge 4$, $\Phi(y) - \Phi(5) \ge -2$, so $a + \Phi(y) - \Phi(5) \ge 2$;
- $x \equiv 3 \pmod{16}$: $a=1$, $y \equiv 5 \pmod 8 \implies y \equiv 5 \pmod{16}$, so $1 + 0 - (-1) = 2$;
- $x \equiv 7 \pmod{16}$: $a=1$, $y \equiv 3 \pmod 8 \implies y \equiv 3 \pmod{16}$, so $1 + (-1) - (-2) = 2$.
Summing around any cycle of length $K$ gives $\sum a_t \ge 2K \implies \mu^* = 2/1 > \log_2 3$. $\square$

**Why the Remaining 53 Single-Bit Families Survive 2-Adically (`[P]`+`[C]`):**
- **`3x+1` EKR stars $\mathcal{S}_j$ ($j=1..8$):** ALL have $\mu^* = 1/1$ because $-1 = \dots 11111_2 \in \mathbb{Z}_2$ is a fixed point with $a(-1) = 1$ and $\mathrm{bit}_j(-1) = 1\ \forall j \ge 1$! (On $\mathbb{N}$, only $\mathcal{S}_1$ is additionally killed by positive-integer exhaustion $v_2(x_0+1)-1$; for $j \ge 2$, long positive runs still occur near $2^m-1$.)
- **`3x+1` surviving complement stars:** `j = 2` has $\mu^* = 3/2$ (witnessed by the real negative cycle $\{-7, -5\} \subset \{1,3\} \pmod 8$!), `j = 4` has $\mu^* = 7/5$, `j = 7` has $\mu^* = 11/7$, `j = 8` has $\mu^* = 4/3$ (all verified identical at $N = 10, 11, 12$).
- **`3x-1` complement stars $\overline{\mathcal{S}}_j$ ($j=1..8$):** ALL have $\mu^* = 1/1$ because $+1 = \dots 00001_2$ is a fixed point with $a(1) = 1$ and $\mathrm{bit}_j(1) = 0\ \forall j \ge 1$.
- **`5x+1` (0/16 Karp kills):** The 2-adic fixed point $-1/3 = \dots 01010101_2$ ($a=1$) sits in every odd-index $\overline{\mathcal{S}}_{2k-1}$ and every even-index $\mathcal{S}_{2k}$ giving $\mu^* = 1/1$ in exact alternating parity (`j=1:b=0, j=2:b=1, ..., j=8:b=1`), while every opposite bit has $\mu^* \le 2/1 < \log_2 5 \approx 2.3219$!

### 3.2 Longest Consecutive Intersecting (EKR) & Hilton–Milner Trajectories (`x_0 < 200,000`, `[C]`)

| Map | Max Consecutive EKR Len (Start) | Max Star Len (Start) | Max Hilton–Milner Len (Start) | Orbits with $\mathrm{HM} \ge 3$ | Orbits with $\mathrm{HM} \ge 8$ |
|---|---:|---:|---:|---:|---:|
| `3x+1` | **77** (`142587`) | 21 (`241643`) | **77** (`142587`) | `98,814` | `88,678` |
| `3x-1` | **61** (`326977`) | 18 (`344581`) | **61** (`326977`) | `98,037` | `87,571` |
| `3x+5` | **84** (`1196563`) | 22 (`11595637`) | **84** (`1196563`) | `98,314` | `86,208` |
| `5x+1` | **60*** (`1877`) | 21 (`809794753`) | **60*** (`1877`) | `99,770` | `99,567` |

*(`5x+1` trajectories capped at 60 odd steps; `1877` remains non-star pairwise intersecting across the entire 60-step prefix.)* Non-star Hilton–Milner intersecting runs vastly outlast EKR star runs (`77` vs `21` on `3x+1`) because two random $\approx 20$-bit sets are disjoint with probability only $\sim (3/4)^{20} \approx 0.0032$, whereas a single shared bit decays as $2^{-L}$.

### 3.3 Erdős–Rado $r$-Sunflowers (`r = 3, 4`) vs. Matched Random Bit-Sets (`[C]`)

Audited over all odd $x_0 \in [3, 4999]$ with orbit length $\ge 6$ (matched random baseline preserves exact bit-length AND exact Hamming weight of every orbit element):
- **`3x+1` ($N = 2,391$ orbits, cap 60 steps):**
  - Mean 3-sunflower triple density: **`0.05132`** vs. Matched-Random **`0.05075`** (**`1.011x`** — indistinguishable from random!).
  - Orbits with $\ge 1$ 3-sunflower: `2,355 / 2,391` (`98.49%`), empty-core ($C=0$) share `29.72%`, mean first 3-SF stopping time $\tau_3 = 9.84$ vs. random `9.62` (max $\tau_3 = 36$ at $x_0 = 2047$; max 3-SF-free orbit prefix length `13` at $x_0 = 2671$).
  - Orbits with $\ge 1$ 4-sunflower: `2,045 / 2,391` (`85.53%`), mean $\tau_4 = 21.13$.
- **`5x+1` ($N = 2,452$ orbits, cap 40 steps):**
  - Mean 3-sunflower triple density: **`0.00286`** vs. Matched-Random **`0.00293`** (**`0.974x`** — indistinguishable from random!).
  - Orbits with $\ge 1$ 3-sunflower: `2,303 / 2,452` (`93.92%`), empty-core share only `7.77%` (rapid bit-width growth), mean $\tau_3 = 14.46$ vs. random `14.15` (max $\tau_3 = 40$ at $x_0 = 2299$; max 3-SF-free prefix `40` at $x_0 = 469$).
  - Orbits with $\ge 1$ 4-sunflower: `510 / 2,452` (`20.80%`), mean $\tau_4 = 23.98$.

---

## Part 4: Complete `404`-Cycle (`3x+d`) + `3` (`5x+1`)-Cycle Extremal Set-System Atlas (`p4_404_cycles_setsystems.c`)

**Corpus Verified:** Exact **`404` primitive nontrivial `3x+d` cycles** ($|d| \le 299$ odd, $3 \nmid d$, $x_{\min} < 200{,}000$; **`5,943` elements**, `max K = 89`, `max x = 2,277,097`) plus **`3` primitive `5x+1` cycles** (`{1,3}`, `{13,33,83}`, `{17,43,27}`). All invariants computed on stripped binary supports $\widetilde{x}_t = (x_t - 1)/2$.

### 4.1 Exact VC & Littlestone Dimension Across All `407` Cycles (`[C]`)
- **Max VC Dimension:** **`5`** (attained by **`8` cycles**, all with $54 \le K \le 89$: `3x+125` ($K=74, \mathrm{Ld}=6, \mathrm{Shat}_5=9$), `3x+143` ($K=80, \mathrm{Ld}=6$), `3x+197` ($K=69, \mathrm{Ld}=6$), `3x+203` ($K=54, \mathrm{Ld}=5$), `3x+245` ($K=66, \mathrm{Ld}=6$), `3x+253` ($K=89, \mathrm{Ld}=6, \mathrm{Shat}_5=7$), `3x+277` ($K=63, \mathrm{Ld}=5$), `3x+281` ($K=64, \mathrm{Ld}=6$)). No cycle in the corpus reaches $\mathrm{VC} = 6$ even when $K \ge 64$!
- **Tight $\mathrm{VC} = \lfloor \log_2 K \rfloor$:** `249 / 407` (`61.18%`).
- **Strict Separation $\mathrm{Ldim} > \mathrm{VC}$:** **`147 / 407` (`36.12%`)** (`146` with `gap = 1`, and **uniquely `1` cycle with `gap = 2`**: `3x+139`, $K = 74$, $\min = 11$, $\max = 4235$, $\mathrm{VC} = 4, \mathrm{Ldim} = 6$).
- **Histograms:** `VC = 1:48, 2:158, 3:137, 4:56, 5:8`; `Ldim = 1:38, 2:137, 3:104, 4:84, 5:37, 6:7`. All three `5x+1` cycles have `VC = Ldim = 1`.

### 4.2 Exact EKR Intersecting Cycles: Star-Intersecting vs. Genuine Hilton–Milner (`[C]`)
- **Total EKR Intersecting Cycles:** **`107 / 407` (`26.29%`)** (all 107 in `3x+d`; `0/3` in `5x+1`).
- **Star-Intersecting ($\bigcap \widetilde{x}_t \neq 0$):** **`35` cycles** (max $K = 7$: `3x-139` `{2747,...,3709}` common $x$-bit `{9}`, and `{3767,...,5069}` common $x$-bit `{2}`; one double-star cycle: `3x+13` $K=5$ `{319,485,367,557,421}` sharing BOTH $x$-bits `{2, 5}`!).
  - **Part 3 Cross-Certification:** **`0` violations** across all `3x-1` and `3x+5` cycles respecting exact $X_{\text{crit}}$ (`0` `3x-1` cycles in $\mathcal{S}_1, \mathcal{S}_3, \mathcal{S}_5, \mathcal{S}_6$; only the two small-seed `3x+5` cycles `{19,31,49}` and `{23,37,29}` avoid bit `7`, both having $x_{\min} \in \{19,23\} < X_{\text{crit}} = 91.12$ and exact mean $5/3 > 29/18$!). Note `{5,7}` on `3x-1` shares bit `2` ($\mathcal{S}_2$ had $\mu^* = 3/2 < \log_2 3$, confirming tightness!).
- **Genuine Hilton–Milner Non-Star Intersecting ($\bigcap \widetilde{x}_t = 0$, pairwise intersecting):** **`72` cycles**!
  - **Record Hilton–Milner real cycle (`K = 24`):** `3x-131` ($K=24$, $\min = 13963$, $\max = 177521$: `{13963, 20879, 31253, 23407, 35045, 26251, 39311, 58901, 44143, 66149, ...}`).
  - Other notable Hilton–Milner cycles: two $K=19$ cycles on `3x-193`, $K=14$ on `3x-139`, $K=12$ on `3x-23`, $K=8$ on `3x-145`, and small triangles like `3x+37` ($K=3$: `{19, 47, 89}`, stripped `{9, 23, 44}` = `{0,3}`, `{0,1,2,4}`, `{2,3,5}` — pairwise intersecting with empty triple intersection!).

### 4.3 Exact Sperner Antichain Cycles & 3-Sunflower-Free Cycles (`[C]`)
- **Sperner Antichains (All-Pairs Bitmask Incomparability):**
  - `246 / 407` cycles contain at least one adjacent-step inclusion ($\widetilde{x}_t \subset \widetilde{x}_{t+1}$ or vice versa);
  - **`91 / 407` (`22.36%`)** cycles are **exact all-pairs Sperner antichains** (ZERO inclusions across all $\binom{K}{2}$ pairs), with **`49` cycles of $K \ge 6$** and record length **`K = 19`** on `3x-193` (`{4897, 7249, 10777, 16069, ...}` and `{6053, 8983, 6689, 9937, ...}` — notice the latter is simultaneously a $K=19$ Hilton–Milner intersecting family AND an all-pairs Sperner antichain!).
- **Erdős–Rado Sunflower-Free Cycles:**
  - Across `392` cycles with $K \ge 3$, mean 3-sunflower triple density is `0.02034`;
  - **`168 / 392` (`42.86%`)** cycles are **completely 3-sunflower-free**, reaching **`max K = 24`** on `3x-131` ($\min = 16099$, $\max = 144881$: `{16099, 24083, 36059, 54023, 80969, ...}`);
  - **`287 / 370` (`77.57%`)** cycles with $K \ge 4$ are **4-sunflower-free**.

### 4.4 Kruskal–Katona Shadow Compression on Uniform-Weight Real Cycle Slices (`[C]`)
- **Per-cycle uniform slices** ($|\mathcal{F}_k(C)| \ge 3$, $k \ge 2$): `798` slices total, mean ratio $|\partial \mathcal{F}| / \partial_k(|\mathcal{F}|) = \mathbf{1.5128}$, max ratio `2.4500` (`k=4` slice of `3x+211`, $K=46$).
- **Exactly `3` real-cycle slices achieve exact Kruskal–Katona optimality (`ratio = 1.0000`):**
  1. `3x-145` ($K=8$, $k=5$, $|\mathcal{F}|=3$),
  2. `3x+103` ($K=22$, $k=6$, $|\mathcal{F}|=3$),
  3. `3x+175` ($K=4$, $k=4$, $|\mathcal{F}|=3$).
- **Aggregated `404`-cycle unique-element union $\mathcal{C}_k$** ($s_2(\widetilde{x}) = k$): rises from ratio `1.2727` ($k=2$, $|\mathcal{C}_2|=49$, $|\partial|=14$, $\partial_2=11$) to peak **`3.0435`** at $k=7$ ($|\mathcal{C}_7|=376$, $|\partial|=1680$, $\partial_7=552$), then falls back to `1.7593` at $k=12$ ($|\mathcal{C}_{12}|=16$, $|\partial|=190$, $\partial_{12}=108$), reflecting spread across a $\sim 21$-bit ambient universe rather than colex concentration.

---

## Honest Epistemic Barrier (`[H]`) — Sealing Continent 308 (Test 335)

1. **What Continent 308 Proves Unconditionally (`[P]`+`[C]`):**
   - Exact learning-theoretic rigidity of Terras parity classes ($\mathrm{VC} = \mathrm{Ldim} = r$ with unique prefix shattering $\mathrm{Shat}_r = 1$ via explicit Hamming-1 parity-collision pairs for all $n \ge r \ge 4$ on `3x+1`/`3x-1` and $r \ge 5$ on `3x+5`/`5x+1`), contrasted with generic $\mathrm{Ldim} > \mathrm{VC}$ separation (`68.35%`) on orbit binary supports.
   - Exact refutation of EKR star-compression (`[R]`): EKR stars saturate the lower shadow (`100%`) while complement stars hit exact Kruskal–Katona `1.0000`; genuine Kruskal–Katona compression on Collatz dynamics occurs instead in the **`3x+d` upward image $\mathcal{I}^+_{m,k}$** via mod-3 even/odd bit bipartition (`-35%` to `-50%` below random).
   - **11 zero-float Karp single-bit kills** of density `50%` — notably proving unconditionally that **no nontrivial `3x+1` cycle and no divergent `3x+1` trajectory can avoid $\mathrm{bit}_1=1$, $\mathrm{bit}_3=1$ (with a 4-line mod-16 Lyapunov proof), $\mathrm{bit}_5=1$, or $\mathrm{bit}_6=1$** (and dually killing EKR stars $\mathcal{S}_1, \mathcal{S}_3, \mathcal{S}_5, \mathcal{S}_6$ on `3x-1`).
2. **Why Extremal Set-System Invariants Cannot Close Global Collatz Cycles or Divergence (`[H]`):**
   - **2-Adic Fixed-Point & Low-Valuation Survival:** On `3x+1`, the 2-adic fixed point $-1 = \dots 11111_2$ ($a=1$) sits inside EVERY EKR star $\mathcal{S}_j$ ($j \ge 1$), preventing 2-adic Karp from killing any positive single-bit star on `3x+1`, while negative/rational 2-adic cycles (like $\{-7,-5\} \subset \overline{\mathcal{S}}_2$) protect infinitely many complement stars $\overline{\mathcal{S}}_j$ (`j = 2, 4, 7, 8, ...`).
   - **Combinatorial Indistinguishability on Real Cycles & Orbits:** Orbit 3-sunflower density (`1.011x` on `3x+1`, `0.974x` on `5x+1`) matches random sets of equal bit-width and Hamming weight; real $3x+d$ cycles freely realize high VC/Littlestone dimensions ($\mathrm{VC}=5, \mathrm{Ldim}=6$), long genuine Hilton–Milner intersecting families (`72` cycles, up to $K=24$), long Sperner antichains (`91` cycles, up to $K=19$), and long 3-sunflower-free sets (`168` cycles, up to $K=24$).
   - **Core Obstruction:** Set-system extremal properties of $\operatorname{supp}_2(\widetilde{x}_t)$ (VC shattering, Kruskal–Katona shadows, EKR/Hilton–Milner intersections, sunflowers) are purely *coordinate-permutation-invariant* or *local-bit-modulus* obstructions; they are blind to the global Archimedean carry-coupling between $2^S$ and $3^K$ required to rule out arbitrary large cycles or divergent trajectories once an orbit visits both $\mathrm{bit}_j=0$ and $\mathrm{bit}_j=1$. Continent 308 (`Test 335`) is therefore cleanly sealed.
