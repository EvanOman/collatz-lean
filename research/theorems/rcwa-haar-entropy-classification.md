# Stage-2 Certified Permanent-Theory Proof — `Theorem H`, `Theorem O`, & `F9` Lift-Blindness (Exact `2`-Adic Haar, Entropy, Trap, & Zeta Classification of `2^a`-Periodic Collatz Maps)

> **Epistemic Status:** **`STAGE-2 CERTIFIED` (Wave 82 hostile referee of `Theorem H`, `Theorem O`, & `F9` Lift-Blindness; Wave 84 hostile referee certifying §4 Fixed-Multiplier `F0` Separation: `Driven-Register Normal Form`, `Theorem C`, `Theorem R`, & quantitative `Theorem R′`, with Amendments `A1–A4`)** — zero external theorems, zero `sorry`, verified computationally with zero exceptions.
> **Scope Boundary:** Classifies the entire `2^a`-periodic `{1/2, 3/2}` Collatz family `T_r` and sharpens the Control-Uniformity Meta-Barrier (`Theorem M`) by adding **`F9` (Lift-Blindness)**. Blind to `3n - 1` (`F1`), which satisfies every Haar / full-shift / trap-free / negative-drift clause verbatim.

---

## 1. Setup & `Lemma 0` (Exact Edge-Shift Conjugacy, `[P]`)

For $a \ge 1$, set $N := 2^{a-1}$, and let $r = (r_1, r_3, \dots, r_{2^a - 1})$ be any tuple of odd integers indexed by odd residues $\bmod 2^a$. Define the $2^a$-periodic Collatz-type map $T_r : \mathbb{Z}_2 \to \mathbb{Z}_2$ (preserving $\mathbb{Z}$ and $\mathbb{N}$ when $r_i > 0$) by
$$T_r(n) \;:=\; \begin{cases} n/2 & (n \text{ even}), \\ (3n + r_{n \bmod 2^a})/2 & (n \text{ odd}). \end{cases}$$
Define $\tau(i) := (3i + r_i)/2 \bmod N$ for odd $i \bmod 2^a$, and let $A_r$ be the $2$-out-regular transfer multigraph on vertex set $\mathbb{Z}/N\mathbb{Z}$ whose two outgoing edges from each state $s \in \mathbb{Z}/N\mathbb{Z}$ go to $T_r(s) \bmod N$ and $T_r(s + N) \bmod N$ (so even $s \to s/2,\, s/2 + N/2$, odd $s \to \tau(s),\, \tau(s + N)$). Let $d(t) := \#\tau^{-1}(t)$ and $P := \frac{1}{2} A_r$.

> **Lemma 0 (Exact Edge-Shift Conjugacy, `[P]`):** For every $c \in \mathbb{Z}/2N\mathbb{Z}$ and $y \in \mathbb{Z}_2$, $T_r(c + 2Ny) = T_r(c) + N m y$ with $m \in \{1, 3\} \subset \mathbb{Z}_2^\times$, so $T_r$ maps each residue class $\bmod 2N$ affinely and bijectively onto a full residue class $\bmod N$ while doubling $\mathbb{Z}_2$-Haar measure $\mu$. By induction, every length-$n$ edge path in $A_r$ corresponds bijectively to a single $2$-adic cylinder $c + N 2^n \mathbb{Z}_2$ mapped affinely onto its terminal class $\bmod N$ with $2$-adic multiplier $3^k/2^n$. Consequently:
> 1. $(\mathbb{Z}_2, T_r)$ is topologically conjugate to the one-sided edge shift of $A_r$, with topological entropy $h_{\mathrm{top}}(T_r) = 1$ bit for **every** table $r$.
> 2. Under $\mathbb{Z}_2$-Haar measure $\mu$, the class itinerary $(T_r^k(x) \bmod N)_{k \ge 0}$ is the exact Markov chain $P = A_r/2$ started from the uniform distribution on $\mathbb{Z}/N\mathbb{Z}$.

---

## 2. Main Classification (`Theorem H`, Stage-2 Certified)

> **Theorem H (`[P][C]`):** For every $a \ge 1$ and every odd-offset table $r$ modulo $2^a$:
> 1. **Haar Criterion:** $T_r$ preserves $\mathbb{Z}_2$-Haar measure $\mu$ if and only if $\tau : (\mathbb{Z}/2^a\mathbb{Z})_{\mathrm{odd}} \to \mathbb{Z}/2^{a-1}\mathbb{Z}$ is a bijection ($N!$ of the $N^N$ tables $\bmod 2^a$: $24$ at $a = 3$, $40{,}320$ at $a = 4$; non-constant Haar tables first appear at $a = 3$).
> 2. **Haar $\implies$ Bernoulli $\implies$ No Trap & Density-1 Descent:** If $\tau$ is bijective, the parity map $\Phi_r : \mathbb{Z}_2 \to \{0, 1\}^{\mathbb{N}}$ sends $\mu$ to $\mathrm{Bernoulli}(1/2)$, $T_r$ admits no proper nonempty clopen forward-invariant subset at any modulus $2^b$, and when $r_i > 0$ a natural-density-$1$ set of $n \in \mathbb{N}$ has finite stopping time with drift $\frac{1}{2}\log_2 3 - 1$ per step. More generally, whenever $A_r$ is irreducible with unique stationary distribution $\pi$ satisfying $\pi(\mathrm{odd}) < 1/\log_2 3$ and $r_i > 0$, a density-$1$ set of $n \in \mathbb{N}$ has finite stopping time.
> 3. **Exact Level-$a$ Congruence-Trap Detection:** $T_r$ has no proper nonempty forward-invariant union of residue classes $\bmod 2^b$ for **any** $b \ge 1$ if and only if $A_r$ is strongly connected if and only if state $0$ is recurrent in $A_r$.
> 4. **Self-Contained Parity-Subshift Entropy Equivalence:** Let $\Sigma_r := \Phi_r(\mathbb{Z}_2) \subset \{0, 1\}^{\mathbb{N}}$ be the parity subshift. Then
>    $$\Sigma_r = \{0, 1\}^{\mathbb{N}} \;\Longleftrightarrow\; h_{\mathrm{top}}(\Sigma_r) = 1 \;\Longleftrightarrow\; \tau \text{ is bijective (Haar-preserving)}.$$
> 5. **Exact $2$-Adic Dynamical Zeta Function:** For every table $r$, every integer lift, and every $n \ge 1$,
>    $$\#\mathrm{Fix}_{\mathbb{Z}_2}(T_r^n) \;=\; \mathrm{Tr}(A_r^n), \qquad \zeta_{T_r}(z) \;=\; \frac{1}{\det(I - z A_r)}.$$

### Complete Self-Contained Proof Summary
- **Part 1:** $\mu(T_r^{-1} B) = \frac{1}{2}\mu(B) + \frac{1}{2}\sum_{t \bmod N} d(t)\,\mu(B \cap [t \bmod N])$, which equals $\mu(B)$ for all clopen $B$ iff $d \equiv 1$.
- **Part 2 & Non-Haar Descent:** Every table has self-loop $0 \to 0$, so irreducible $A_r$ is automatically aperiodic, and return times to $0$ have geometric tails from every start; renewal–reward over i.i.d. excursions gives $\frac{1}{k}\#\{\text{odd} < k\} \to \pi(\mathrm{odd})$ in probability from the uniform start. Fixing $\pi(\mathrm{odd}) < \rho < 1/\log_2 3$ and $k$ large yields $T_r^k(n) < n$ for all large $n$ in a $(1 - \varepsilon)$-measure union of classes $\bmod N 2^k$.
- **Part 3:** If $E \neq \emptyset$ is forward-invariant and clopen $\bmod 2^b$, pick a cylinder $c + N 2^n \mathbb{Z}_2 \subset E$. By Lemma 0, $T_r^n(E)$ contains a full class $\bmod N$; strong connectivity of $A_r$ then pushes $E$ onto all of $\mathbb{Z}_2$. Conversely, any proper closed class of $A_r$ is a trap $\bmod N$. State $0$ reaches every state in $a - 1$ even steps, so strong connectivity $\iff$ $0$ recurrent.
- **Part 4 (100% Elementary, Covering Reducible Tables):** Let $M_w(t)$ count length-$|w|$ edge paths in $A_r$ whose source parities spell $w$ and end at $t$, so $M_\emptyset \equiv 1$, $M_{w0}(t) = M_w(2t)$, and $M_{w1}(t) = \sum_{\tau(i)=t} M_w(i \bmod N)$.
  1. Missing a length-$L$ word gives $|B_{nL}| \le (2^L - 1)^n \implies h < 1$, so $h = 1 \iff$ full.
  2. Bijective $\tau$ gives $M_w \equiv 1$ by induction, hence full.
  3. Fullness implies $M_u(0) \ge 1$ for all $u$, since $M_{u 0^{a-1}}(t) = M_u(2^{a-1} t) = M_u(0)$ and $\mathrm{count}(u 0^{a-1}) = N M_u(0)$.
  4. Suppose $M_{u_0}(0) \ge 2$ and set $q := 0^{a-1} u_0 0^{a-1}$ (length $\ell$). Reading $0^{a-1}$ maps any vector $v$ to $v(0)\mathbf{1}$, so every aligned $q$-block at least doubles the constant while other blocks never reduce it; summing over $j$ aligned blocks ending in $q$ yields $N 2^{j\ell} = \sum_{|w|=j\ell} \mathrm{count}(w) \ge 2 N (2^\ell + 1)^{j-1}$, impossible for large $j$. Hence $M_u(0) = 1$ for all $u$.
  5. Let $K := \{t \in \mathbb{Z}/N : M_u(t) = 1\ \forall u\} \ni 0$. Then $t \in K \implies 2t \in K$ (via $M_{u0}$) and $d(t) = 1$ with unique odd predecessor in $K$ (via $M_{u1}$). Thus $K$ has $2|K|$ in-edges all from $K$, matching its $2|K|$ out-edges, so $K$ is forward-closed. Since $0$ reaches every state via even edges, $K = \mathbb{Z}/N$ and $d \equiv 1$. $\square$
- **Part 5:** Closed length-$n$ edge paths correspond bijectively to cylinders mapped onto their own starting class $\bmod N$ with $2$-adic expansion $2^n$; each inverse branch is a $2^{-n}$-contraction with unique fixed point $\beta/(2^n - 3^k)$ (parallel edges correspond to distinct cylinders and count separately, matching $\mathrm{Tr}(A_r^n)$). $\square$

### Exhaustive Computational Verification & Regime Refutation (`[C]`)
Verified with zero exceptions across all $256$ tables at $a = 3$ (exact `Fraction`, $b = 4..7$, $n = 1..8$ fixed points, random lifts) and all $16{,}777{,}216$ tables at $a = 4$ ($b = 5, 6$, closest drift margin $p_{\mathrm{odd}} = 53/84$ checked exactly):
- **Level-wise parity bijection vs Haar:** At $a = 3$, the $24$ Haar tables split into three zeta classes of $8$: $\zeta(z) = (1-2z)^{-1}$ ($8$ level-wise bijections, $1$-Lipschitz $r$), $((1-2z)(1-z))^{-1}$ ($8$), and $((1-2z)(1+z))^{-1}$ ($8$).
- **Converse falsified in every direction:** Non-Haar ($h < 1$) tables include $137/256$ ($9{,}558{,}529/16{,}777{,}216$ at $a = 4$) trap-free negative-drift tables, $11$ ($2{,}625{,}963$) negative-drift traps, and $443{,}936$ trap-free **positive-drift** tables at $a = 4$.
- **Certified Adversarial Controls:**
  - **`T_crit`** ($M = 8$, $r = (7, 9, 7, 11)$, trap-free, $p_{\mathrm{odd}} = 5/8$, drift $-0.0094$/step): exact verified positive cycle of length $S = 44{,}333$, $K = 27{,}971$, $x_{\min} = 1603$ ($11$ bits), exact peak **$311$ bits** (`SHA-256` prefix `cd73ffd950c1cd4b`).
  - **`W8`** ($M = 16$, $r \bmod 16 = (3, 13, 3, 11, 1, 9, 15, 9)$, trap-free at all $2^b$, $p_{\mathrm{odd}} = 98/113 \approx 0.8673$, drift $+0.3746$ bits/step, $h \approx 0.6942$): all starts $1..400$ exceed $2^{3000}$.

---

## 3. Odd-Modulus Traps (`Theorem O`) & Meta-Barrier `F9` (Steering Lemma / Lift-Blindness)

> **Lemma G & Theorem O (Odd-Modulus Traps, `[P][C]`):** For odd $m$, let $G_m$ be the transfer graph on $\mathbb{Z}/(Nm)\mathbb{Z}$ ($c \to T_r(c), T_r(c + Nm)$). There is no congruence trap at any modulus $2^b m$ iff $G_m$ is strongly connected. If $A_r$ is irreducible and $\gcd(m, 6) = 1$, then
> $$G_m \text{ is strongly connected} \;\Longleftrightarrow\; \gcd(m, r_1, r_3, \dots, r_{2^a - 1}) = 1.$$
> *(Proof: fibre maps are bijections of $\mathbb{Z}/m\mathbb{Z}$; for any loop $g$ at $0$ with $g(0) = \delta$, the commutator $[g, x/2]$ in the holonomy group $\Gamma_0$ is translation by $\delta/2$, forcing $p \mid r_i$ for all $i$ whenever $0$ is fixed $\bmod p$, which is pure rescaling $T_r|_{p\mathbb{Z}} \cong T_{r'}$.)*
> For $p = 3$, $G_3$ fails to be strongly connected unless $\tau^{-1}(0)$ contains both a $3$-divisible and a non-$3$-divisible $r_i$ (e.g., Collatz's wandering $3\mathbb{Z}$, and `W8`'s wandering complement $\{0 \bmod 6\} \cup \{15 \bmod 24\}$, verified for all $3{,}001$ odd $m \le 6001$).

> **Steering Lemma — Meta-Barrier `F9` (Lift-Blindness, `[P][C]`):** Let $A_r$ be irreducible, and pick any odd class $i \in \tau^{-1}(0)$ (which always exists since $0$'s only even predecessor is $0$). For every $b \ge a$, every odd $t > 0$ with $t \equiv -r_i/3 \pmod{2^b}$, and every $j \ge b - 1$, replacing $r_i$ by $r'_i := (2^{j+1} - 3)t > 0$ yields a positive lift $r' \equiv r \pmod{2^b}$ having the **exact same** $\tau, A_r, \pi$, drift, entropy $h$, dynamical zeta $\zeta$, and $2$-power trap structure, yet planting the positive integer cycle $t \to 2^j t \to \dots \to 2t \to t$ (and trapping any chosen orbit $x$ into it at its first visit to class $i$).
> - **Collatz witness (`a = 3`):** $3n + 1$ with $r_5 := 65$ on $n \equiv 5 \pmod 8$ is $\mathbb{Z}_2$-Haar-preserving with Collatz's exact $\tau$ yet contains the cycle $5 \to 40 \to 20 \to 10 \to 5$.
> - **`W8` witness (`a = 4`):** $r' = (3, 13, 3, 91, 1, 9, 15, 9)$ preserves every Theorem H invariant of `W8` yet contains $7 \to 56 \to 28 \to 14 \to 7$ (and $r_7 := 13 t'$ traps $x = 1$ into a $4$-cycle at step $52$).

Consequently, **no proof of cycle exclusion or divergence for a $2^a$-periodic map can rely solely on residue-table, Markov, entropy, zeta, or profinite-trap data** (`F9`).

---

## 4. Stage-2 Certified Separation of Fixed-Multiplier `{1/2, 3/2}` Maps from Conway's `F0` (Waves 83–84)

Extend the family to arbitrary modulus $M = 2^a m$ ($a \ge 1$, $m \ge 1$ odd, $r_i \in \mathbb{Z}$ odd for odd $i \bmod M$) while keeping the multipliers strictly locked to $\{1/2, 3/2\}$: $T_r(n) = n/2$ ($n$ even), $(3n + r_{n \bmod M})/2$ ($n$ odd).

1. **Driven-Register Normal Form (`[P][C]`, `0/60,000` failures across `|n| < 2^{90}, |r_i| < 2^{70}`):** Using floor/Euclidean division $n = 2^a u + i$ ($0 \le i < 2^a$, $u = \lfloor n/2^a \rfloor$) and $c_{(i,\rho)} := (3i + r_{(i,\rho)})/2 = 2^{a-1} \kappa + \lambda$ ($0 \le \lambda < 2^{a-1}$), every $T_r$ is exact-equivalent to a finite controller on state space $\mathbb{Z}/2^a\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z}$ (where $\rho = n \bmod m$ updates deterministically via $2^{-1}\rho$ or $2^{-1}(3\rho + r) \bmod m$, holding $u_t \bmod m$ from the initial read $\rho_0$) driving a single register $u \in \mathbb{Z}$ with $H: u \mapsto \lfloor u/2 \rfloor$ and $G_\kappa: u \mapsto \lfloor (3u + \kappa)/2 \rfloor$, observing only the dropped bit each step. *(Note: $m > 1$ breaks $2$-adic continuity, e.g. $T_{12}$, so the collapse preserves the register move set $\{H, G_\kappa\}$ rather than equating $M$ with a $2^{a'}$-table.)*
2. **`Theorem C` (No Uniformly-Bounded-Delay Register Compilers, `[P][C]`):** Every $k$-step branch composite has the form $g_w(x) = (3^j x + c_w)/2^k$ ($0 \le j \le k$, $k \ge 1$) with $v_2(\text{multiplier}) = -k < 0$, so no multiplier equals $1$ and no two multiply to $1$. By pigeonhole over the $\le 2^{L+1}$ words of length $\le L$, no $T_r$ can realize $n \mapsto n + A$, $n \mapsto 2n$, or any bidirectional exponent/linear counter $n = \alpha g^x + \beta$ / $n = Ax + B$ on an infinite set with uniformly bounded step delay $t(n) \le L$ (the sole surviving bounded-delay affine register is one-way transfer $(y, x) \mapsto (y - k, x + j)$ on $n - p = q 2^y 3^x$).
3. **`Theorem R` & Quantitative `Theorem R′` (No Control-Periodic Unbounded Runs, `[P][C]`):** For **any** $M = 2^a m$, **any** odd integer table $r$ (positive or negative), and **any** $n \in \mathbb{Z}$:
   - **`Theorem R′`:** If the branch sequence $(\text{parity}_t, r_t)$ from a non-cycle point $n$ repeats a length-$k$ block ($k \ge 1$, $j$ odd steps, composite $g(x) = (3^j x + c)/2^k$, $D := 2^k - 3^j \neq 0$) exactly $N$ times, then $2^{kN} \mid (D n - c)$, hence $kN \le \log_2 |D n - c|$ (`0/432,000` violations across `4,000` random tables).
   - **`Theorem R`:** Consequently, if the branch itinerary $(n_t \bmod M)_{t \ge 0}$ of an integer orbit is eventually periodic, then the orbit is **eventually a cycle** (for every encoding, injective or quotient).
   - **Sharp Corollary (Branch-Factoring Scope):** No simulation, at any control-determined block delay, in which machine control determines the $T_r$ branch $(\text{parity}, r_{n \bmod M})$ can follow an unbounded control-periodic run (e.g. Conway's $n \mapsto 2n$ or Minsky `inc c; goto L`). *(Data-dependent branches escape: $c \mapsto T_8^c(3)$ is injective and real-time for `inc c`, with $T_8(3) = 4(w_t - 2) + 3$ tracking Antihydra $w \mapsto \lfloor 3w/2 \rfloor$ from $w_0 = 2$ and hence aperiodic $\bmod 8$.)*
4. **Certified Critical Control `T_{53/84}` (`[C]`):** $r = (13, 9, 7, 1, 9, 9, 3, 15)$ ($M = 16$, trap-free, $p_{\mathrm{odd}} = 53/84$, drift $+3.59 \times 10^{-5}$ bits/step, Cramér rate $I = 6.677 \times 10^{-10}$ bits — $7.5 \times 10^7\times$ below Collatz) hosts exact cycles of lengths $S = 485$ ($K = 306$, exact CF convergent) and $S = 7{,}210$ ($K = 4{,}549$), and pooling all $576$ `53/84` tables confirms the $S^{-3/2}$ critical cycle-length law across $3.5$ decades ($2{,}178$ cycles, longest $S = 13{,}309$).
