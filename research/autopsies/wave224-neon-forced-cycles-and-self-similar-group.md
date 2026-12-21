# Wave 224-Neon (Part II): Backwards Forced-Cycle Disproof Engine (`14` Forced Cycles, Exact $2.024\times 10^{14}$-Word `(34,54)` Certification, Two-Block Cyclotomic Kill `g=3..11`, & CRT-MITM Ceiling, `Test 576`), and Weakly Branch Self-Similar Collatz Group $\mathcal{G}_{\mathrm{Col}} \le \operatorname{Aut}(\mathcal{T}_2)$ & Sign-Sensitive Isometry $R_\infty = -3\,Q_\infty$ (`Test 577`)

> **Candidate Dossier `#241`** · **Zero-Incrementalism / Big-Break Markdown (`0` LOC Lean)** · Both parts independently replayed (`14.45 s` and `14.43 s`, `0` errors) and hygiene-verified.
>
> - **Part I (`Wave 224-Neon-A`, `Test 576` — Backwards Forced-Cycle / Disproof Engine):**
>   - **14 independently certified primitive forced cycles (`[C]`):** forces `(41, 65)` `3x + 551` (`x_min = 212,665`, killing `49.44/58.54` bits = `84.4%` of `D`, leaving only `19*29`), `(38, 61)` `3x + 20743` (`76.0%`), and a 134-step `(134, 213)` cycle killing all five small primes `17*521*2081*4337*30119` (`51.10` bits) simultaneously.
>   - **Four new unconditional theorems (`[P][C]`):** (1) **Universal Balanced-Halves Factorization (`Thm 3.1`)** yielding an exact $O(\sqrt{N})$ decision algorithm that exhaustively certifies all **`2.024 \times 10^{14}` words of `(34, 54)` in `2.18 s`** (`0` primitive cycles for `d \in \{1, 5, 71, 355\}`) and all `6.11 \times 10^9` words of `(24, 38)` in `0.019 s`; (2) **Zero-Baker Two-Block Cyclotomic Exclusion (`Thm 3.2`)** killing all primitive $w \in \{A, B\}^g$ cycles of `3x + 1` for all $3 \le g \le 11$ and all $(K_0, S_0)$; (3) **Local Deformation Window Barrier (`Thm 3.3`)** forbidding edits inside any window $< 0.63093\,S$ from staying in the `(D/d)`-fiber; and (4) **CRT-MITM Entropy Ceiling (`Thm 4.1`)** proving sequential prime forcing exhausts all $2^{0.949956 S}$ words even on 100%-smooth $D$ with $\ge c S^{-\mu} 2^{0.050044 S}$ unkilled.
> - **Part II (`Wave 224-Neon-D`, `Test 577` — Self-Similar Group $\mathcal{G}_{\mathrm{Col}} = \langle Q_\infty, M_3, T_1 \rangle \le \operatorname{Aut}(\mathcal{T}_2)$ & Sign-Sensitive Isometry $R_\infty = -3\,Q_\infty$):**
>   - **Weak branching & non-solvability (`[P]`):** explicit rigid stabilizer word $u_{q,d} = (\mathrm{id}, v_{q,d})$ with ergodic odometer $v_{q,d}$ proves $\mathcal{G}_{q,d}$ is a **fractal, level-transitive, infinite-state, weakly branch, non-solvable self-similar group** for all $q \equiv 3 \pmod 4$.
>   - **Nowhere-density, pro-$2$ sign-blindness, & Schreier plateau (`[P][C]`):** hereditary two-bit portrait law ($\dim_H(\mathcal{K}) = 3/4$) + exact BSGS (`n = 1..9`) prove $\dim_H(\overline{\mathcal{G}_{\mathrm{Col}}}) \le 43/64 = 0.671875 < 1$ ($\le 19/64$ for `5x+1`), show $G_n(3x+1) = G_n(3x-1) = G_n(3x+5)$ identically for $n \le 8$, and find stable Schreier-graph spectral gap plateaus through `n = 16` (`65,536` vertices; `~0.0991` for `3x+1` vs solvable `BS(1,3)` collapsing to `0.0285`).
>   - **Exact theory of sign-sensitive $R_\infty = -3\,Q_\infty$ (`[P][C]`):** proves `n \in \mathcal{B}_1 \iff R_\infty(n) \in \mathbb{N}_{\ge 1}` (100% sign-sensitive!), zero-error bit-length law $\lceil \log_2 R_\infty(n) \rceil = \tau_1^T(n)$, sharp $13/5$ growth floor ($R_\infty(n)/n \ge 13/5$, equality iff $n = 5\cdot 2^a$), exact integer fixed points $\{0\} \cup \{2^k\}$, exact arithmetic characterization of $R_\infty(\mathcal{B}_1)$ (`481/481` matches), and exact counting dimension $\log_2(4/3) = 0.415037$.

---

## Part I (`Wave 224-Neon-A`, `Test 576`): Backwards Forced-Cycle Disproof Engine & Cyclotomic / Deformation Obstructions

# Backwards Forced-Cycle Engineering for $3x + 1$: Smooth-Denominator Census, Prime-by-Prime CRT-Automaton + MITM Forcing, Exact Square-Root Balanced-Halves Certification, Two-Block Cyclotomic Exclusions, and the Three-Wall Forcing Obstruction

> **Epistemic Tag Legend:** `[P]` = rigorously proved theorem; `[C]` = verified by exact arithmetic / reproducible C11 & Python computation (`replay.sh`, `14.33 s`, `0` errors, `ulimit -v 240000`, `timeout 12s`); `[R]` = established literature result; `[H]` = heuristic / open problem.
>
> **Bottom-Line Status:** No nontrivial $3x + 1$ cycle ($d(w) = 1$) was found. Working 100% backwards from $Q_1(w) \equiv 0 \pmod{D}$ ($D = 2^S - 3^K > 0$), this investigation delivers:
> 1. **Smooth/Factorable $D = 2^S - 3^K$ Census (`319` targets, $K \le 500$ + $(665, 1054)$) & Prime-by-Prime CRT-Automaton + MITM Forcing Engine (`[C]`):** Certifies **`14/14`** independently verified primitive cycles across major upper convergents, smoothest coprime denominators, and composite multiples — killing up to **`51.10` bits** at $(134, 213)$ (all five small prime factors simultaneously), **`49.44 / 58.54` bits (`84.4%`)** at the tightest unexhausted upper convergent $(41, 65)$ (forcing a brand-new primitive $3x + 551$ cycle at $x_{\min} = 212{,}665$), and **`45.39 / 59.73` bits (`76.0%`)** at $(38, 61)$ (forcing a brand-new primitive $3x + 20{,}743$ cycle at $x_{\min} = 136{,}825$).
> 2. **Universal Balanced-Halves Factorization Theorem for Even Shapes $(2K_0, 2S_0)$ (`[P][C]`):** Proves that *every* cycle $w \in \mathcal{W}(2K_0, 2S_0)$ admits a cyclic bit-rotation $\sigma^t w = A \Vert B$ with equal-weight halves $A, B \in \mathcal{W}(K_0, S_0)$ decoupling $D = D_0 C_2$ into $D_0 \mid d(Q(A)+Q(B))$ and $C_2 \mid d(Q(A)-Q(B))$. This yields an exact $O(\sqrt{N})$ decision algorithm that exhaustively certifies **all $2.024 \times 10^{14}$ words of $(34, 54)$** in `2.18 s` (`0` primitive cycles for $d \in \{1, 5, 71, 355\}$; exact global minimal primitive cycles $3x + 3607$ at $x_{\min} = 195{,}577$ and $3x + 14303$ at $x_{\min} = 528{,}385$) and **all $6.107 \times 10^9$ words of $(24, 38)$** (`0` primitive $3x - 1$ cycles; exact minimal $3x - 131$ at $x_{\min} = 10{,}883$ and $3x - 311$ at $x_{\min} = 25{,}559$).
> 3. **Two-Block Cyclotomic Exclusion Theorem (`[P][C]`):** Proves unconditionally (without Baker) that **zero** primitive two-block $3x + 1$ cycles $w \in \{A, B\}^g$ ($A, B \in \mathcal{W}(K_0, S_0)$) exist for **every $g \in \{3, 4, 5, 6, 7, 8, 9, 10, 11\}$ and every $(K_0, S_0)$** — with exact coprime-to-$6$ resultant $|\operatorname{Res}(\Phi_g, P_\varepsilon)|_{(6)} = 1$ for all $g \in \{3, \dots, 8\}$ — and finite effective bounds for all prime powers $g = p^a \ge 3$ and all fixed $d$.
> 4. **Local Deformation Window Barrier (`[P][C]`) & The CRT-MITM Entropy Ceiling (`[P]`):** Proves that local edits within any window $L < \lfloor \log_3(D/d) \rfloor + 2 \approx 0.63093\,S$ cannot even preserve $D/d \mid Q_1(w)$ (verified exhaustively across all $1$- and $2$-swaps around eight real tiny-$d$ cycles, including $3x + 29$ at $(41, 65)$, $x_{\min} = 3{,}811$), and derives the exact three-regime minimax wall $P_{\mathrm{eff}} \le \min(\frac{1}{4} M_{\mathrm{auto}} W_{\mathrm{tot}}^2,\; \frac{1}{2} W_{\mathrm{tot}}\sqrt{N_1},\; N_1)$ governing why smoothness boosts forcing in Regime 1 yet collapses against the invariant $\delta_0 = 1 - H(\alpha) = 0.05004447$ bit deficit before reaching $d = 1$.

---

## 1. Exact Backwards Setup

Let $1 \le K < S$ with $\alpha := 1/\log_2 3 = 0.6309297536\ldots$, $H(\alpha) = 0.9499555272\ldots$, and $\delta_0 := 1 - H(\alpha) = 0.0500444728\ldots$. Write $\mathcal{W}(K, S) = \{w \in \{0, 1\}^S : |w|_1 = K\}$ and $\mathcal{W}_1(K, S) = \{w \in \mathcal{W}(K, S) : w_0 = 1\}$ of size $N_1 = \binom{S-1}{K-1} \asymp S^{-1/2} 2^{H(\alpha) S}$. For $w \in \mathcal{W}(K, S)$ with `1`-bit positions $0 \le a_0 < a_1 < \dots < a_{K-1} < S$, set:
$$Q(w) \;:=\; \sum_{j=0}^{K-1} 3^{K-1-j} 2^{a_j}, \qquad D \;:=\; 2^S - 3^K, \qquad d(w) \;:=\; \frac{|D|}{\gcd(Q(w), |D|)}.$$
When $w_0 = 1$ (written $Q_1(w)$), $\gcd(Q_1(w), 6) = \gcd(D, 6) = 1$, and $w$ realizes a positive odd periodic orbit of the Syracuse map $T_d(x) = (3x + \operatorname{sgn}(D) d)/2^{v_2(3x + \operatorname{sgn}(D) d)}$ starting at $x_0 = d\,Q_1(w)/|D|$ if and only if $d(w) \mid d$ (`[P]`). Forcing a genuine nontrivial $3x + 1$ counterexample is therefore equivalent to constructing a primitive word $w \in \mathcal{W}_1(K, S)$ with $D > 0$ and $d(w) = 1$.

---

## 2. Front 1 — Smooth/Factorable $D = 2^S - 3^K$ Census & Prime-by-Prime CRT-Automaton + MITM Forcing

### 2.1 Smooth & Factorable Denominator Census ($K \le 500$ and $(665, 1054)$) `[C]`

In `exp1_smooth_census.py` (`1.40 s`), we scan `319` targets — all near-convergents $S = \lceil K \log_2 3 \rceil$ for $K \le 219$, all tight upper approximations ($\log_2(D) - S < -3.5$) and high-gcd composites up to $K \le 500$, all upper convergents up to $(306, 485)$, key lower convergents (`sign = -1`: $(53, 84)$, $(65, 103)$, $(665, 1054)$), and composite multiples $(g K_0, g S_0)$ ($g \le 5$). Each denominator is factored via exact algebraic cyclotomic splitting for $g = \gcd(K, S) > 1$, trial division ($p \le 50{,}000$), Pollard $p - 1$, Brent Pollard-rho, and Miller–Rabin primality testing, ranked by smoothness ratio $\rho_{\mathrm{sm}} := \log_2(F_{\max}) / \log_2(|D|)$ (where $F_{\max}$ is the largest prime factor or unfactored composite `C<bits>`).

| $(K, S)$ | Sign | $g$ | $\log_2|D|$ | $\log_2 N_1$ | Deficit $\log_2(|D|/N_1)$ | $\rho_{\mathrm{sm}}$ | Exact Factorization of $|2^S - 3^K|$ |
|---|---:|---:|---:|---:|---:|---:|---|
| $(17, 27)$ | $+$ | $1$ | $22.3$ | $22.3$ | $-0.07$ | $0.620$ | $5 \cdot 71 \cdot 14303$ |
| $(29, 46)$ | $+$ | $1$ | $40.7$ | $40.0$ | $+0.66$ | $0.625$ | $39409 \cdot 44110909$ |
| **$(41, 65)$** | $+$ | $1$ | **$58.5$** | **$57.8$** | **$+0.75$** | $0.604$ | **$19 \cdot 29 \cdot 17021 \cdot 44835377399$** |
| $(53, 84)$ | $-$ | $1$ | $75.1$ | $75.7$ | $-0.56$ | $0.523$ | $11 \cdot 467 \cdot 11979433 \cdot 657030219467$ |
| $(53, 85)$ | $+$ | $1$ | $84.0$ | $77.0$ | $+6.95$ | $0.645$ | $963226723 \cdot 20039290957242383$ |
| $(65, 103)$ | $-$ | $1$ | $97.0$ | $93.5$ | $+3.46$ | $0.328$ | $5 \cdot 409 \cdot 15217 \cdot 276191 \cdot 4871903 \cdot 3817447343$ |
| $(94, 149)$ | $+$ | $1$ | $142.3$ | $137.0$ | $+5.26$ | $0.690$ | $7^3 \cdot 30809 \cdot 1765553 \cdot C_{99}$ |
| $(147, 233)$ | $+$ | $1$ | $225.9$ | $216.5$ | $+9.42$ | $0.874$ | $5 \cdot 73984847 \cdot C_{198}$ |
| $(200, 317)$ | $+$ | $1$ | $309.4$ | $296.0$ | $+13.36$ | $0.922$ | $2593 \cdot 6791 \cdot C_{286}$ |
| $(253, 401)$ | $+$ | $1$ | $392.7$ | $375.7$ | $+17.00$ | $0.985$ | $53 \cdot C_{387}$ |
| $(306, 485)$ | $+$ | $1$ | $475.1$ | $455.3$ | $+19.74$ | $0.860$ | $929 \cdot 84958721 \cdot 1437465479 \cdot C_{409}$ |
| $(665, 1054)$ | $-$ | $1$ | $1039.5$ | $995.3$ | $+44.22$ | $0.995$ | $37 \cdot C_{1035}$ |
| **$(34, 54)$** | $+$ | $2$ | $50.2$ | $47.5$ | $+2.72$ | **$0.322$** | **$5 \cdot 71 \cdot 3607 \cdot 14303 \cdot 73013$** *(100% smooth)* |
| $(51, 81)$ | $+$ | $3$ | $77.8$ | $72.9$ | $+4.90$ | $0.714$ | $5 \cdot 71 \cdot 14303 \cdot 52024479480558217$ |
| **$(68, 108)$** | $+$ | $4$ | $105.2$ | $98.4$ | $+6.81$ | **$0.234$** | **$5 \cdot 61 \cdot 71 \cdot 3607 \cdot 14303 \cdot 73013 \cdot 22120513 \cdot 25709821$** |
| $(58, 92)$ | $+$ | $2$ | $87.6$ | $83.2$ | $+4.42$ | **$0.294$** | $7 \cdot 541 \cdot 643 \cdot 39409 \cdot 44110909 \cdot 57082867$ |
| $(82, 130)$ | $+$ | $2$ | $124.5$ | $119.1$ | $+5.48$ | $0.430$ | $5 \cdot 19 \cdot 29 \cdot 1091 \cdot 17021 \cdot 44835377399 \cdot 13449401379393197$ |
| **$(36, 60)$** | $+$ | $12$ | $59.8$ | $54.3$ | $+5.53$ | **$0.190$** | **$5 \cdot 7 \cdot 13 \cdot 59 \cdot 97 \cdot 127 \cdot 661 \cdot 1753 \cdot 2617$** *(100% smooth)* |
| **$(50, 80)$** | $+$ | $10$ | $78.7$ | $72.2$ | $+6.47$ | **$0.236$** | **$11 \cdot 13 \cdot 191 \cdot 251 \cdot 499 \cdot 9931 \cdot 36791 \cdot 392851$** *(100% smooth)* |
| **$(57, 91)$** | $+$ | $1$ | $89.5$ | $82.5$ | $+7.00$ | **$0.395$** | **$5 \cdot 1699 \cdot 60259 \cdot 39060001 \cdot 45303586897$** *(#1 smooth $g=1$)* |
| **$(37, 59)$** | $+$ | $1$ | $56.8$ | $52.3$ | $+4.49$ | **$0.406$** | **$5^3 \cdot 47 \cdot 2475787 \cdot 8674781$** *(#2 smooth $g=1$)* |
| **$(38, 61)$** | $+$ | $1$ | $59.7$ | $54.4$ | $+5.35$ | **$0.477$** | **$7 \cdot 17 \cdot 1033 \cdot 20743 \cdot 374524783$** *(#3 smooth $g=1$)* |
| $(49, 78)$ | $+$ | $1$ | $75.7$ | $70.2$ | $+5.57$ | $0.508$ | $431 \cdot 613 \cdot 629569 \cdot 378347894423$ |
| **$(134, 213)$** | $+$ | $1$ | $211.5$ | $197.8$ | $+13.65$ | $0.758$ | **$17 \cdot 521 \cdot 2081 \cdot 4337 \cdot 30119 \cdot C_{161}$** *(`51.1` small bits!)* |

**Key Structural Findings (`[C]`):**
1. **Sign-flip precision:** $(53, 84)$, $(65, 103)$, and $(665, 1054)$ satisfy $2^S < 3^K$ ($D < 0$, i.e., $3x - 1$ convergents); their positive $3x + 1$ counterparts $(53, 85)$ and $(65, 104)$ carry $+6.95$ and $+8.03$ bits of deficit.
2. **Unique near-critical $3x + 1$ convergent:** After the already-exhausted $(17, 27)$ and $(29, 46)$, **$(41, 65)$ is the single tightest unexhausted positive convergent in all of Collatz** ($\log_2(D / N_1) = +0.75$ bits, expected hits $\approx 0.596$), and it splits cleanly into four primes $19 \cdot 29 \cdot 17021 \cdot 44835377399$. Every larger upper convergent through $K = 700$ suffers a monotonically worsening deficit ($+5.26$ bits at $(94, 149)$, $+9.42$ at $(147, 233)$, $+13.36$ at $(200, 317)$, $+19.74$ at $(306, 485)$).
3. **100%-smooth composite targets exist:** $(34, 54)$ ($\max p = 73{,}013$), $(36, 60)$ ($\max p = 2{,}617$), $(50, 80)$ ($\max p = 392{,}851$), and $(68, 108)$ ($\max p = 25.7\text{M}$) are completely smooth — providing the decisive testbed for whether smoothness alone breaks the Collatz wall.

### 2.2 Prime-by-Prime CRT-Automaton + Two-Half MITM Forcing Engine (`exp3_crt_mitm_forcer.c`) `[C]`

To kill the maximum possible bit-width of $D = M_{\mathrm{auto}} \cdot M_{\mathrm{hash}} \cdot M_{\mathrm{rem}}$ directly backwards:
1. **Exact 1-Bit Reachability DP Automaton:** Split $[1, S)$ into Left $[1, S_L)$ (weight $k_L$, length $L_1 = S_L - 1$) and Right $[S_L, S)$ (weight $k_R = K - 1 - k_L$, length $L_2 = S - S_L$), so $Q_1(w) = 3^{K-1} + Q_L(u) + Q_R(v)$. Build exact 1-bit reachability tables $\mathrm{reach}_L(t, k, r)$ and $\mathrm{reach}_R(t, k, r)$ modulo $M_{\mathrm{auto}}$ using cyclic bitset shifts (requiring only $L \cdot k \cdot M_{\mathrm{auto}} / 8$ bytes — `< 8 MB` even at $S = 213, M_{\mathrm{auto}} = 8{,}857$).
2. **Zero-Division Backward CRT Sampler + Hash-Collision Forcing:** Precompute 2D weight tables $w_{\mathrm{auto}}[t][k]$ and $w_{\mathrm{hash}}[t][k]$. For paired residue buckets $(r_L, r_R)$ satisfying $3^{K-1} + r_L + r_R \equiv 0 \pmod{M_{\mathrm{auto}}}$, backward-walk the reachability tables with hypergeometric marginal branching $k/(t+1)$ (guaranteed zero dead ends and 100% divisibility by $M_{\mathrm{auto}}$), hash Left words by $Q_L(u) \bmod M_{\mathrm{hash}}$, and probe Right words at $(-3^{K-1} - Q_R(v)) \bmod M_{\mathrm{hash}}$. Every collision automatically satisfies $M_{\mathrm{auto}} M_{\mathrm{hash}} \mid Q_1(w)$ and is checked against all known prime factors of $D$.
3. **Independent Arbitrary-Precision Verification (`verify_witnesses.py`):** Every forced witness is independently verified in Python arbitrary-precision arithmetic for exact $(K, S)$, exact $\gcd(Q_1(w), D)$, exact odd $x_0 = d(w) Q_1(w)/D$, exact $K$-step Syracuse orbit closure $T_{d(w)}^K(x_0) = x_0$ with total valuation $S$, and exact primitivity (minimal period $= K$).

| Target $(K, S)$ | $M_{\mathrm{auto}}$ | $M_{\mathrm{hash}}$ | Effective Words | Hits | Forced $d(w)$ | Bits Killed / Total | Verified Odd $x_{\min}$ | Time |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Calib $(17, 27)$ | $71$ | $14{,}303$ | $3.83 \times 10^9$ | $19{,}089$ | **$5$** | `19.95 / 22.28` (`89.6%`) | $187$ | `0.02 s` |
| Conv $(29, 46)$ | $1$ | $44{,}110{,}909$ | $9.00 \times 10^8$ | $14$ | **$39{,}409$** | `25.39 / 40.66` (`62.5%`) | $2{,}385{,}071$ | `0.01 s` |
| Smooth $(38, 61)$ | $119$ | $3.869 \times 10^{11}$ | $6.69 \times 10^{13}$ | $1$ | **$20{,}743$** | **`45.39 / 59.73` (`76.0%`)** | **$136{,}825$** | `1.03 s` |
| **Conv $(41, 65)$ (A)** | **$17{,}021$** | **$4.484 \times 10^{10}$** | **$8.58 \times 10^{14}$** | **$1$** | **$551$** | **`49.44 / 58.54` (`84.4%`)** | **$212{,}665$** | `2.85 s` |
| Conv $(41, 65)$ (B) | $551$ | $4.484 \times 10^{10}$ | $5.33 \times 10^{13}$ | $5$ | $17{,}021$ | `44.49 / 58.54` (`76.0%`) | $5{,}655{,}475$ | `0.35 s` |
| Smooth $(37, 59)$ | $5{,}875$ | $8{,}674{,}781$ | $5.29 \times 10^{12}$ | $86$ | $2{,}475{,}787$ | `35.57 / 56.81` (`62.6%`) | $45{,}494{,}473$ | `0.07 s` |
| Smooth $(49, 78)$ | $431$ | $3.783 \times 10^{11}$ | $2.84 \times 10^{14}$ | $1$ | $3.859 \times 10^8$ | `47.21 / 75.74` (`62.3%`) | $4{,}831{,}294{,}075$ | `0.90 s` |
| Smooth $(57, 91)$ | $8{,}495$ | $4.530 \times 10^{10}$ | $7.65 \times 10^{14}$ | $2$ | $2.354 \times 10^{12}$ | `48.45 / 89.55` (`54.1%`) | $9.158 \times 10^{12}$ | `0.36 s` |
| Conv $(94, 149)$ | $343$ | $5.439 \times 10^{10}$ | $4.20 \times 10^{13}$ | $3$ | $\approx 2^{98.17}$ | `44.08 / 142.26` (`31.0%`) | $\approx 2^{107.86}$ | `0.61 s` |
| Conv $(147, 233)$ | $5$ | $73{,}984{,}847$ | $3.12 \times 10^9$ | $13$ | $\approx 2^{197.43}$ | `28.46 / 225.89` (`12.6%`) | $\approx 2^{206.69}$ | `0.06 s` |
| Conv $(200, 317)$ | $2{,}593$ | $6{,}791$ | $6.48 \times 10^{10}$ | $3{,}684$ | $\approx 2^{285.34}$ | `24.07 / 309.41` (`7.8%`) | $\approx 2^{294.63}$ | `0.05 s` |
| **Smooth $(134, 213)$** | **$8{,}857$** | **$2.718 \times 10^{11}$** | **$2.21 \times 10^{15}$** | **$2$** | $\approx 2^{160.38}$ | **`51.10 / 211.47` (`24.2%`)** | $\approx 2^{162.58}$ | `1.33 s` |
| Comp $(58, 92)$ | $3{,}787$ | $3.670 \times 10^{10}$ | $2.37 \times 10^{14}$ | $2$ | $1.738 \times 10^{12}$ | `46.98 / 87.64` (`53.6%`) | $\approx 2^{46.83}$ | `0.27 s` |
| Comp $(82, 130)$ | $2{,}755$ | $4.484 \times 10^{10}$ | $3.37 \times 10^{14}$ | $3$ | $\approx 2^{77.72}$ | `46.81 / 124.54` (`37.6%`) | $\approx 2^{84.24}$ | `0.54 s` |

All **`14/14`** witnesses passed exact arbitrary-precision verification as genuine **primitive** orbits (`0` errors). Notably, at $(41, 65)$ the engine killed $17021 \times 44835377399 = 763{,}142{,}958{,}708{,}379$ (`49.44` of `58.54` bits), producing the exact primitive $3x + 551$ cycle (`word = 0x187d7c9ed71f4b1fb`, $x_{\min} = 212{,}665$), leaving only the two tiny primes $19 \cdot 29 = 551$ unkilled.

---

## 3. Front 2 — Cyclotomic Block Engineering & Local Deformation Attacks

### 3.1 Exact Square-Root Balanced-Halves Factorization for Even Shapes $(2K_0, 2S_0)$ `[P][C]`

**Theorem 3.1 (Universal Balanced-Halves Factorization for Even-Shape Cycles) `[P]`:**
Let $1 \le K_0 < S_0$, put $D_0 := 2^{S_0} - 3^{K_0}$ and $C_2 := 2^{S_0} + 3^{K_0}$ (so $D = 2^{2S_0} - 3^{2K_0} = D_0 C_2$ with $\gcd(D_0, C_2) = 1$ and $\gcd(D, 6) = 1$), and let $d$ be any odd integer with $3 \nmid d$. Then **every** periodic orbit $w \in \mathcal{W}(2K_0, 2S_0)$ of $3x + d$ admits a cyclic bit-rotation $\sigma^t w = A \Vert B$ with equal-weight halves $A, B \in \mathcal{W}(K_0, S_0)$ satisfying the completely decoupled system:
$$D_0 \;\Big|\; d\big(Q(A) + Q(B)\big) \qquad \text{AND} \qquad C_2 \;\Big|\; d\big(Q(A) - Q(B)\big).$$
Moreover, $w$ is **primitive** (not a $2$-fold repetition of a $(K_0, S_0)$ cycle) if and only if $A \neq B$, in which case $Q(A) \neq Q(B)$ (by strict $\mathbb{Z}$-injectivity of $Q$) and $0 < |Q(A) - Q(B)| < (2^{S_0 - K_0} - 1)(3^{K_0} - 2^{K_0})$.

*Proof.* Let $k(t)$ denote the Hamming weight of the cyclic length-$S_0$ window $[t, t + S_0)$ in $w$, and set $f(t) := k(t) - K_0$. Since $k(t) + k(t + S_0) = 2K_0$, we have $f(t + S_0) = -f(t)$, while each unit shift changes the window weight by at most $1$ ($|f(t+1) - f(t)| \le 1$). By the discrete Intermediate Value Theorem, there exists $t \in \{0, \dots, S_0 - 1\}$ with $f(t) = 0$, giving $\sigma^t w = A \Vert B$ with $A, B \in \mathcal{W}(K_0, S_0)$. By single-bit cyclic rotation invariance, $D \mid d\,Q(w) \iff D \mid d\,Q(AB)$. Expanding $Q(AB) = 3^{K_0} Q(A) + 2^{S_0} Q(B)$:
- Modulo $D_0$: $3^{K_0} \equiv 2^{S_0} \pmod{D_0}$, so $Q(AB) \equiv 2^{S_0}(Q(A) + Q(B)) \pmod{D_0}$.
- Modulo $C_2$: $2^{S_0} \equiv -3^{K_0} \pmod{C_2}$, so $Q(AB) \equiv 3^{K_0}(Q(A) - Q(B)) \pmod{C_2}$.
Since $\gcd(D_0, C_2) = 1$ and $\gcd(D_0 C_2, 6) = 1$, Chinese Remainder gives the exact equivalence. Finally, $A = B \iff w$ has period dividing $S_0$, and for $A \neq B$, $v_2(Q(A) - Q(B)) < S_0$ forces $Q(A) \neq Q(B)$. $\square$

**Algorithmic Consequence (`[P][C]`):** Deciding the existence of **any** primitive $3x + d$ cycle across the entire $\binom{2S_0}{2K_0}$-word space of $(2K_0, 2S_0)$ reduces **with zero false negatives** to sorting/matching a single list of size $|\mathcal{W}(K_0, S_0)| = \binom{S_0}{K_0} = O(S_0^{1/4} \sqrt{N})$. In `exp2_g2_balanced_exact.c` (packing $(Q(A) \bmod |D_0|,\; Q(A) \bmod C_2)$ into one 64-bit key, `135 MB` peak RAM, two-half lookup table + radix sort), we exhaustively decide three even shapes — including **all $2.024 \times 10^{14}$ words of the 100%-smooth $(34, 54) = 2 \cdot (17, 27)$** in `2.18 s`:

| $(2K_0, 2S_0)$ | Sign | $|\mathcal{W}(K_0, S_0)|$ | Total Words Decided | Exhaustive $d = 1$ | $|D_0|$-Killed Pairs / Exact Min $d$ | $C_2$-Killed Pairs / Exact Min $d$ | Certified Minimal Primitive Witnesses (`x_min`) | Time |
|---|---:|---:|---:|---:|---|---|---|---:|
| $(10, 16)$ | $+$ | $56$ | $5.005 \times 10^3$ | **`0`** | `130` / $d = 499$ | `0` / — | None below $499$ | `0.000 s` |
| $(24, 38)$ | $-$ | $50{,}388$ | $6.107 \times 10^9$ | **`0`** | `174,574` / **$d = 131$** | `654` / **$d = 311$** | $3x - 131$ ($x_{\min} = 10{,}883$); $3x - 311$ ($x_{\min} = 25{,}559$) | `0.019 s` |
| **$(34, 54)$** | $+$ | **$8{,}436{,}285$** | **$2.024 \times 10^{14}$** | **`0`** | `7,147,401` / **$d = 3{,}607$** | `69,549` / **$d = 14{,}303$** | **$3x + 3607$ ($x_{\min} = 195{,}577$); $3x + 14303$ ($x_{\min} = 528{,}385$)** | **`2.175 s`** |

Additional exact $(34, 54)$ certifications (`[C]`):
- **Exhaustive small-$d$ exclusion:** Across all $2.024 \times 10^{14}$ words of $(34, 54)$, there are **exact `0` primitive cycles** for $d = 1$, $d = 5$, $d = 71$, and $d = 355$ (`182` balanced pairs at $d = 14{,}303$, `1,018` at $d = 71{,}515$).
- **Real $3x + 5$ $(17, 27)$ block-pairing test (`x = 187, 347`):** Among all $27 \times 27 = 729$ cyclic-shift pairings $(\sigma^{t_1}(187), \sigma^{t_2}(347))$, **`198/729`** kill the entire $D_0 = 5 \cdot 71 \cdot 14303$ for free, yet **not a single one** divides even $3{,}607$ or $73{,}013$ ($\min d(AB) = C_2 = 263{,}357{,}891$ identically, and likewise for $187 \times 187$).

### 3.2 Two-Block Cyclotomic Exclusion Theorem ($g \ge 3$) & Multi-Block $g = 3$ Audit `[P][C]`

Can we concatenate two distinct equal-weight blocks $A, B \in \mathcal{W}(K_0, S_0)$ (such as the real $3x + 5$ cycles at $(17, 27)$) into an aperiodic $g$-block word $w = A_1 \cdots A_g \in \{A, B\}^g$ ($g \ge 3$) to force $\Phi_g(2^{S_0}, 3^{K_0}) \mid Q(w)$? **No — algebraically impossible!**

**Theorem 3.2 (Two-Block Cyclotomic Exclusion Theorem) `[P][C]`:**
Let $g \ge 3$, $1 \le K_0 < S_0$, $u := 2^{S_0}$, $v := 3^{K_0}$, and let $A \neq B \in \mathcal{W}(K_0, S_0)$ be any two distinct equal-weight blocks. For any binary pattern $\varepsilon \in \{0, 1\}^g$, define the $g$-block word $w(\varepsilon) = A_1 \cdots A_g \in \{A, B\}^g$ ($A_i = A$ if $\varepsilon_{i-1} = 0$, $B$ if $\varepsilon_{i-1} = 1$) and its indicator polynomial $P_\varepsilon(x) := \sum_{j=0}^{g-1} \varepsilon_j x^j$. Let $R_{(6)}(\varepsilon)$ denote the largest divisor of $|\operatorname{Res}_x(\Phi_g(x), P_\varepsilon(x))|$ coprime to $6$.
1. **(Universal Cyclotomic Divisibility Law `[P]`):** If $w(\varepsilon)$ realizes a $3x + d$ cycle (with $\gcd(d, 6) = 1$) and $\Phi_g(x) \nmid P_\varepsilon(x)$, then
   $$\Phi_g(2^{S_0}, 3^{K_0}) \;\le\; |d| \cdot R_{(6)}(\varepsilon) \cdot (2^{S_0 - K_0} - 1)(3^{K_0} - 2^{K_0}).$$
2. **(All Prime Powers $g = p^a \ge 3$ `[P]`):** Whenever $g = p^a \ge 3$ is a prime power and $\varepsilon$ is primitive (not periodic of period $p^{a-1}$), $\Phi_g(x) \nmid P_\varepsilon(x)$ holds unconditionally, with explicit $(K_0, S_0)$-independent bound
   $$0 \;<\; R_{(6)}(\varepsilon) \;\le\; |\operatorname{Res}_x(\Phi_g, P_\varepsilon)| \;\le\; \left(\frac{g^2}{4\,\varphi(g)}\right)^{\varphi(g)/2}$$
   (sharpening to $\left(\frac{p+1}{4}\right)^{(p-1)/2}$ for prime $g = p$, attained with equality at $p = 3, 7, 11$ by Paley quadratic-residue difference sets!). Since $\Phi_g(2^{S_0}, 3^{K_0}) \asymp 2^{\varphi(g) S_0}$ with $\varphi(g) \ge 2$ while $(2^{S_0 - K_0} - 1)(3^{K_0} - 2^{K_0}) < 2^{1.36907 S_0}$, at most finitely many effectively bounded $S_0 \le S_0(g, d)$ can ever occur for any fixed $(g, d)$.
3. **(Zero-Exception $3x + 1$ Exclusion for $3 \le g \le 11$ `[P][C]`):** By exact Bareiss-determinant evaluation of all $7{,}996$ primitive patterns for $3 \le g \le 11$ (`exp4_deform_and_cyclotomic.py`), **zero** primitive patterns vanish at $\zeta_g$, $R_{(6)}(\varepsilon) = 1$ identically for all $g \in \{3, 4, 5, 6, 7, 8\}$ (and $\le 19, 25, 89$ for $g = 9, 10, 11$), and $\Phi_g(2^{S_0}, 3^{K_0}) > R_{(6)}(\varepsilon) (2^{S_0 - K_0} - 1)(3^{K_0} - 2^{K_0})$ holds for **every $1 \le K_0 < S_0$**. Hence **zero primitive two-block $3x + 1$ cycles exist for any $g \in \{3, 4, 5, 6, 7, 8, 9, 10, 11\}$ and any $(K_0, S_0)$ — without Baker and with zero exceptions!**

*Proof.* Write $Q(A_i) = Q(A) + \varepsilon_{i-1}(Q(B) - Q(A))$. Then
$$Q(w(\varepsilon)) \;=\; Q(A)\,\frac{u^g - v^g}{u - v} \;+\; \big(Q(B) - Q(A)\big)\,P_\varepsilon^{\mathrm{hom}}(u, v),$$
where $P_\varepsilon^{\mathrm{hom}}(u, v) = \sum_{j=0}^{g-1} \varepsilon_j u^j v^{g - 1 - j}$. Since $\Phi_g(u, v) \mid \frac{u^g - v^g}{u - v}$ for all $g \ge 2$, $\Phi_g(u, v) \mid d\,Q(w(\varepsilon))$ iff $\Phi_g(u, v) \mid d(Q(B) - Q(A)) P_\varepsilon^{\mathrm{hom}}(u, v)$. Writing $P_\varepsilon^{\mathrm{hom}}(u, v) = u^{t} v^{s} \tilde{G}(u, v)$ with $\tilde{G}$ having leading and trailing coefficients $1$, Sylvester's homogeneous resultant identity yields $A\Phi_g + B\tilde{G} = R \cdot v^m$ and $C\Phi_g + E\tilde{G} = R \cdot u^m$ with $R = \pm \operatorname{Res}_x(\Phi_g, P_\varepsilon) \in \mathbb{Z}$. Since $\gcd(u, v) = 1$ and $\gcd(\Phi_g(u, v), 6) = 1$, $\gcd(\Phi_g(u, v), P_\varepsilon^{\mathrm{hom}}(u, v)) \mid R_{(6)}(\varepsilon)$. Because $A \neq B$, $0 < |Q(B) - Q(A)| \le (2^{S_0 - K_0} - 1)(3^{K_0} - 2^{K_0})$, proving (1). For (2), $\Phi_{p^a}(x) = \sum_{j=0}^{p-1} x^{j p^{a-1}} \mid P_\varepsilon(x)$ implies $\varepsilon_{s + j p^{a-1}}$ is constant in $j$ for each $s \bmod p^{a-1}$, contradicting primitivity; Parseval $\sum_{k=1}^{g-1} |P_\varepsilon(\zeta_g^k)|^2 = r(g - r) \le g^2/4$ and AM-GM over the $\varphi(g)$ primitive roots give the bound. For (3), check elementary lower bounds: $\Phi_3, \Phi_4, \Phi_5, \Phi_6, \Phi_7, \Phi_8 \ge uv > (2^{S_0 - K_0} - 1)(3^{K_0} - 2^{K_0})$ (using $\Phi_6(u,v) = (u-v)^2 + uv \ge uv$), while $\Phi_9 \ge 3 u^3 v^3$, $\Phi_{10} = (u-v)^2(u^2+uv+v^2) + u^2 v^2 \ge u^2 v^2$ (with $\Phi_{10}(4, 3) = 181 > 25$), and $\Phi_{11} > 2 u^5 v^5$, all strictly exceeding $R_{(6)} (2^{S_0-K_0}-1)(3^{K_0}-2^{K_0})$ for all $1 \le K_0 < S_0$. $\square$

| $g$ | $\varphi(g)$ | Primitive Patterns | Vanishing ($\text{Res}=0$) | $\max |\operatorname{Res}|$ | $\max R_{(6)}$ | AM-GM Ceiling (Prime) | Zero-Exception $3x+1$ Excluded? |
|---:|---:|---:|---:|---:|---:|---:|---|
| $3$ | $2$ | $6$ | $0$ | $1$ | **`1`** | $1.00$ | **YES (`[P]`)** |
| $4$ | $2$ | $12$ | $0$ | $2$ | **`1`** | composite | **YES (`[P]`)** |
| $5$ | $4$ | $30$ | $0$ | $1$ | **`1`** | $2.25$ | **YES (`[P]`)** |
| $6$ | $2$ | $54$ | $0$ | $4$ | **`1`** | composite | **YES (`[P]`)** |
| $7$ | $6$ | $126$ | $0$ | $8$ | **`1`** | $8.00$ (tight!) | **YES (`[P]`)** |
| $8$ | $4$ | $240$ | $0$ | $9$ | **`1`** | composite | **YES (`[P]`)** |
| $9$ | $6$ | $504$ | $0$ | $19$ | $19$ | composite | **YES (`[P][C]`)** |
| $10$ | $4$ | $990$ | $0$ | $25$ | $25$ | composite | **YES (`[P][C]`)** |
| $11$ | $10$ | $2{,}046$ | $0$ | $243$ | $89$ | $243.00$ (tight!) | **YES (`[P][C]`)** |
| $12$ | $4$ | $4{,}020$ | **`24`** *(first!)* | $64$ | $37$ | composite | First composite vanishing sum |

**Three-Distinct-Block $g = 3$ Audit (`[C]`):** When $3$ distinct blocks $A_1, A_2, A_3 \in \mathcal{W}(K_0, S_0)$ are allowed, the Archimedean collapse lifts, restoring the full $\delta_0 = 0.05004447$ deficit. An exhaustive exact 3-SUM check over all $1{,}287^3 = \mathbf{2{,}131{,}746{,}903}$ equal-weight triples of $(24, 39) = 3 \cdot (8, 13)$ ($D_0 = 7 \cdot 233 = 1{,}631$, $\Phi_3 = 2113 \cdot 77569 = 163{,}903{,}297$) finds **`0` primitive $d = 1$ triples** and `12` primitive $\Phi_3$-killed triples, with $\min d = 1{,}631 = D_0$.

### 3.3 Reverse Deformation from Real Tiny-$d$ Cycles & The Local Window Barrier `[P][C]`

**Theorem 3.3 (Local Deformation Window Barrier) `[P]`:**
Let $w \in \mathcal{W}_1(K, S)$ realize a real $3x + d$ cycle ($M_0 := |D|/d \mid Q_1(w)$, $\gcd(M_0, 6) = 1$). Suppose $w' \in \mathcal{W}_1(K, S) \setminus \{w\}$ is obtained by modifying $w$ strictly inside a contiguous window $[A, A + L)$ of length $L$ (preserving total Hamming weight $K$). If $w'$ even remains inside the $M_0$-fiber ($M_0 \mid Q_1(w')$), then:
$$M_0 \;\le\; (2^{L - k_0} - 1)(3^{k_0} - 2^{k_0}) \;<\; 3^{L - 1} \quad \Longrightarrow \quad L \;\ge\; \lfloor \log_3 M_0 \rfloor + 2 \;=\; \mathbf{0.630930\,S} - O(\log(d S)).$$
*Proof.* Since $w$ and $w'$ agree on prefix $[0, A)$ and suffix $[A + L, S)$, both blocks cancel identically over $\mathbb{Z}$: $Q_1(w') - Q_1(w) = 2^A 3^{k_R}(H(u') - H(u)) \neq 0$. Because $\gcd(M_0, 6) = 1$, $M_0 \mid (H(u') - H(u))$, whence $M_0 \le |H(u') - H(u)| < 3^{L - 1}$. $\square$

Exhaustive $1$-swap ($d_H = 2$) and $2$-swap ($d_H = 4$) audits (`exp4_deform_and_cyclotomic.py`, `[C]`) around **eight real primitive tiny-$d$ cycles** — including the exact real $3x + 29$ cycle at $(41, 65)$ ($x_0 = 3{,}811$, $M_0 = 14{,}499{,}716{,}215{,}459{,}201$) — confirm that local edits violently shatter $M_0$:

| Real Cycle ($3x + d$, $x_0$) | $(K, S)$ | $M_0 = D/d$ | Proved Min Window | $1$-Swaps Tested / Keep $M_0$ / Min Prim $d'$ | $2$-Swaps Tested / Keep $M_0$ / Min $d'$ (Min Span) |
|---|---|---:|---:|---|---|
| $3x + 5$ ($x_0 = 19, 23$) | $(3, 5)$ | $1$ | $2/5$ | `4` / `4` / $5$ | `1` / `1` / $5$ (`4`) |
| $3x + 7$ ($x_0 = 5$) | $(2, 4)$ | $1$ | $2/4$ | `2` / `2` / $7$ *(1-swap $d'=1$ is imprimitive $1010$)* | `0` / `0` / $7$ |
| $3x + 11$ ($x_0 = 13$) | $(8, 14)$ | $893$ | $8/14$ | `42` / **`0`** / $209$ | `315` / `1` / $11$ (span `12 >= 8`) |
| $3x + 13$ ($x_0 = 131$) | $(15, 24)$ | $186{,}793$ | $13/24$ | `126` / **`0`** / $186{,}793$ | `3,276` / `1` / $13$ (span `16 >= 13`) |
| **$3x + 5$ ($x_0 = 187$)** | $(17, 27)$ | $1{,}015{,}513$ | **`14/27`** | `160` / **`0`** / $1{,}015{,}513$ | `5,400` / **`0`** / $14{,}303$ |
| **$3x + 5$ ($x_0 = 347$)** | $(17, 27)$ | $1{,}015{,}513$ | **`14/27`** | `160` / **`0`** / $71{,}515$ | `5,400` / **`0`** / $14{,}303$ |
| **$3x + 29$ ($x_0 = 3{,}811$)** | **$(41, 65)$** | **$1.450 \times 10^{16}$** | **`35/65`** | **`960` / `0` / $7.631 \times 10^{14}$** | `215,280` *(ball size $\ll M_0$)* |

---

## 4. Front 3 — Surgical Post-Mortem: The Three Walls Stopping Forced Cycle Creation

Why did every backwards forcing engine — even on **100%-smooth** denominators like $(34, 54)$ and $(36, 60)$, even on the near-critical convergent $(41, 65)$ ($\log_2(D/N_1) = +0.75$ bits), and even starting from genuine $d = 5, 11, 13, 29$ cycles — stall strictly short of $d(w) = 1$?

### Theorem 4.1 (The CRT-MITM Entropy Ceiling & Bucket-Exhaustion Law) `[P]`
Let a word space $\mathcal{W}_1(K, S)$ of size $N_1 = \binom{S-1}{K-1} \approx 2^{H(\alpha) S}$ be split into Left/Right halves of sizes $N_L \approx N_R \approx \sqrt{N_1}$. Suppose a prime-by-prime CRT automaton enforces $Q_1(w) \equiv 0 \pmod{M_{\mathrm{auto}}}$ across $B \le M_{\mathrm{auto}}$ residue buckets using a total word-generation budget $W_{\mathrm{tot}}$ (equally split as $L_b = W_{\mathrm{tot}}/(2B)$ Left and Right words per bucket, with distinctness requiring $L_b \le N_L / M_{\mathrm{auto}}$ under uniform bucket occupancy). Then the effective number of candidate words tested against the remaining modulus $D / M_{\mathrm{auto}}$ obeys the exact three-regime minimax ceiling:
$$P_{\mathrm{eff}} \;=\; M_{\mathrm{auto}} \cdot B \cdot L_b^2 \;=\; \frac{M_{\mathrm{auto}}}{B} \cdot \frac{W_{\mathrm{tot}}^2}{4} \;\le\; \min\!\left(\;\underbrace{\frac{M_{\mathrm{auto}}\, W_{\mathrm{tot}}^2}{4}}_{\text{Regime 1: super-MITM}},\;\; \underbrace{\frac{W_{\mathrm{tot}}\, N_L}{2}}_{\text{Regime 2: bucket-dry}},\;\; \underbrace{N_L N_R}_{\text{Regime 3: Collatz deficit}}\;\right).$$
*Proof.* $B \ge 1$ gives the first term; $L_b \le N_L / M_{\mathrm{auto}}$ implies $B \ge W_{\mathrm{tot}} M_{\mathrm{auto}} / (2 N_L)$, which cancels $M_{\mathrm{auto}}$ to give the second term; $B \le M_{\mathrm{auto}}$ and $L_b \le N_L / M_{\mathrm{auto}}$ give $P_{\mathrm{eff}} \le M_{\mathrm{auto}} \cdot M_{\mathrm{auto}} (N_L / M_{\mathrm{auto}})(N_R / M_{\mathrm{auto}}) = N_L N_R \le N_1$. $\square$

### Unified Three-Wall Autopsy (`[P][C]`)
1. **Wall 1 — Smoothness Does Not Bypass the $\delta_0 = 0.05004447$ Entropy Deficit (Theorem 4.1):**
   - In **Regime 1** ($N_L \gg M_{\mathrm{auto}} W_{\mathrm{tot}}$, e.g. $(57, 91)$, $(94, 149)$, $(134, 213)$), smooth factors give a real **multiplicative $M_{\mathrm{auto}}\times$ super-MITM boost** — allowing our engine to kill `51.10` bits at $(134, 213)$ in `1.33 s` with only $5 \times 10^5$ samples/side.
   - In **Regime 2** ($M_{\mathrm{auto}} > N_L / W_{\mathrm{tot}}$, directly observed at $(41, 65)$ with $M_{\mathrm{auto}} = 17{,}021$, where each bucket holds only $\approx 13{,}265$ Left/Right words), buckets run dry, forcing $B \propto M_{\mathrm{auto}}$ and **canceling the smoothness boost identically**.
   - In **Regime 3** (exhaustive limit), even if $D = p_1 \cdots p_r$ is **100% smooth**, imposing prime factors sequentially collapses the surviving CRT automaton to $O(1)$ words as soon as $\prod_{i=1}^t p_i \approx N_1 = 2^{0.949956 S}$, leaving an unavoidable **$D / M_{\mathrm{forced}} \ge c S^{-\mu} 2^{0.050044 S}$** unkilled cofactor — because the multiplicative rank-shift $3^{K-1-j} 2^{a_j}$ couples bits globally, preventing independent prime-by-prime satisfaction without paying the full $\log_2 p_i$ entropy tax per prime.
2. **Wall 2 — Cyclotomic Block Forcing Is Caught Between Rigid Algebraic Collapse ($g \ge 3$, 2 blocks) and Exact Deficit Preservation ($g = 2$ or $\ge 3$ distinct blocks):**
   - Two-block forcing for $3 \le g \le 11$ is **algebraically dead** (Theorem 3.2, zero exceptions).
   - Balanced $g = 2$ forcing (`(2K_0, 2S_0)`) yields an extraordinary square-root algorithmic speedup (Theorem 3.1, certifying $2.024 \times 10^{14}$ words of $(34, 54)$ in `2.18 s`), **yet preserves the exact deficit** $\binom{S_0}{K_0}^2 / (D_0 C_2) \asymp S_0^{\mu - 1} 2^{-\delta_0 S}$ (`0` primitive hits for $d = 1, 5, 71, 355$).
3. **Wall 3 — Fiber Rigidity Against Local Deformation (Theorem 3.3):**
   - Known real tiny-$d$ cycles ($d = 5, 11, 13, 29$) are **isolated islands** in Hamming geometry: any edit of window width $< 0.63093\,S$ is provably ejected from the $D/d$-fiber over $\mathbb{Z}$, while any fixed-radius $r$-swap neighborhood has size $O(S^{2r}) = 2^{o(S)} \ll D/d$. Moving from $d = 29$ to $d = 1$ at $(41, 65)$ requires a global $\Theta(S)$-bit jump across an exponentially sparse, decorrelated fiber.

---

## 5. Reproducible Verification Suite (`replay.sh`) `[C]`

All computations are self-contained in `exp1_smooth_census.py`, `exp2_g2_balanced_exact.c`, `exp3_crt_mitm_forcer.c`, `verify_witnesses.py`, `exp4_deform_and_cyclotomic.py`, and `replay.sh`. Both C11 binaries compile cleanly under `gcc -O2 -Wall -Wextra -Werror -std=c11` and execute under `ulimit -v 240000` and `timeout 12s`.

- **End-to-end replay result:** `0` errors, **`14/14`** independently verified primitive forced orbits (`verify_witnesses.py`), exact certification of **`2.024e14`** words of $(34, 54)$ and **`2.132e9`** triples of $(24, 39)$, total wall time **`14.33 s`** (`< 15 s`).


---

## Part II (`Wave 224-Neon-D`, `Test 577`): Self-Similar Collatz Group $\mathcal{G}_{\mathrm{Col}} \le \operatorname{Aut}(\mathcal{T}_2)$ & Sign-Sensitive Isometry $R_\infty = -3\,Q_\infty$

# The Self-Similar Collatz Group $\mathcal{G}_{\mathrm{Col}} \le \operatorname{Aut}(\mathcal{T}_2)$ and the Sign-Sensitive Collatz Isometry $R_\infty = -3\,Q_\infty$

**[R] Reading convention.** `[P]` marks a complete mathematical proof (with explicit citation where an external result is invoked). `[C]` marks an exact finite computation reproduced by the standalone C11/Python verification suite (`front1_group.c`, `front1_schreier.c`, `front2_r_inf.c`, `verify_algebra.py`, `replay.sh`; `0` errors under `gcc -O2 -Wall -Wextra -Werror -std=c11`, `240 MB` virtual-memory cap, and `12 s` per-step timeout). `[R]` marks a refuted inference, scope boundary, or structural barrier. `[H]` marks an open question. Every tag governs its section, display, or table until the next tag. No resolution of the Collatz conjecture is claimed.

---

## Executive Summary

We investigate two closely linked $2$-adic tree-automorphism structures attached to the shortcut Collatz map $T(2u)=u$, $T(2u+1)=3u+2$ and its parity-encoding isometry $Q_\infty(x) = \sum_{j=0}^\infty (T^j(x)\bmod 2)\,2^j \in \operatorname{Aut}(\mathcal{T}_2)$:

1. **The 3-generator self-similar Collatz group $\mathcal{G}_{\mathrm{Col}} = \langle Q_\infty, M_3, T_1 \rangle \le \operatorname{Aut}(\mathcal{T}_2)$:**
   - `[P]` $\mathcal{G}_{\mathrm{Col}}$ is a **fractal (recurrent), level-transitive, infinite-state self-similar group** (hence *not* a finite-state automaton group, as $Q_\infty$ has infinitely many distinct sections $Q_\infty|_u = Q_\infty T_1^{T^m(u)} M_3^{K_m(u)}$).
   - `[P]` **Weak branching & non-solvability:** For every odd multiplier $q \equiv 3 \pmod 4$ and odd offset $d$ (in particular $3x+1, 3x-1, 3x+5$), the explicit word
     $$u_{q,d} := M_q T_1^{-1} Q_\infty^{-1} T_1 Q_\infty T_1^{q+d} \in \mathcal{G}_{q,d}$$
     lies in the level-1 rigid stabilizer $\operatorname{Rist}_{\mathcal{G}_{q,d}}(1)$ with $u_{q,d} = (\mathrm{id},\, v_{q,d})$, where $v_{q,d}$ is an **ergodic odometer** ($s_j(v_{q,d}) = 1$ for all $j \ge 0$). Combined with non-abelianness of $L := \pi_1(\operatorname{Rist}_{\mathcal{G}_{q,d}}(1))$ (certified explicitly mod $16$ by $[v_{q,d}, M_q v_{q,d} M_q^{-1}] \ne \mathrm{id}$), this proves $C_{\mathcal{G}_{q,d}}(L) = \{\mathrm{id}\}$ and establishes that **$\mathcal{G}_{q,d}$ is weakly branch**: every rigid vertex stabilizer $\operatorname{Rist}_{\mathcal{G}_{q,d}}(w)$ ($w \in \{0,1\}^*$) is infinite and non-abelian. Hence $\mathcal{G}_{\mathrm{Col}}$ is not solvable, not virtually solvable, and contains an infinite direct sum $\bigoplus_{k\ge 1} \operatorname{Rist}_{\mathcal{G}_{\mathrm{Col}}}(0^k 1)$ of non-abelian subgroups.
   - `[P][C]` **Strict nowhere-density and exact Hausdorff-dimension upper bound:** Every element of $\mathcal{G}_{\mathrm{Col}}$ obeys an exact **two-bit symmetric portrait law** at every vertex $w \in \mathcal{T}_2$, confining $\overline{\mathcal{G}_{\mathrm{Col}}}$ inside a proper closed self-similar overgroup $\mathcal{K} \subsetneq \operatorname{Aut}(\mathcal{T}_2)$ of exact Hausdorff dimension $3/4$. Exact deterministic Schreier–Sims computations of $G_n = \mathcal{G}_{\mathrm{Col}}|_n \le W_n$ through $n = 8$ and certified level $n = 9$ yield $\log_2 |G_n| = 1, 3, 7, 13, 25, 47, 90, 176, 348$, tightening the rigorous upper bound to
     $$\dim_H(\overline{\mathcal{G}_{\mathrm{Col}}}) \;\le\; \frac{43}{64} = 0.671875 < 1, \qquad \dim_H(\overline{\mathcal{G}_{5x+1}}) \;\le\; \frac{19}{64} = 0.296875.$$
   - `[C]` **Pro-$2$ sign-blindness across $3x+1, 3x-1, 3x+5$:** Both $M_{-1} \bmod 2^n$ and $M_5 \bmod 2^n$ lie inside $G_n(3x+1)$ for all $1 \le n \le 8$, so $G_n(3x+1) = G_n(3x-1) = G_n(3x+5)$ are **literally identical subgroups of $W_n$** through $n = 8$. By contrast, the carry-free polynomial group $\mathcal{G}_{\mathrm{CF}}$ has the same quotient orders $2^1,\dots,2^{348}$ through $n=9$ yet is **non-isomorphic** to $\mathcal{G}_{\mathrm{Col}}$ already at $n=5$ (derived series $[25,21,14,4,0]$ vs $[25,21,15,6,0]$).
   - `[C][H]` **Schreier-graph spectral gap:** On $\mathbb{Z}/2^n\mathbb{Z}$ ($n = 3 \dots 16$), the solvable affine subgroup $\langle T_1, M_3 \rangle \cong BS(1,3)$ has spectral gap $1 - \lambda_2$ decaying steadily from $0.3876$ to $0.0285$, whereas $\mathcal{G}_{\mathrm{Col}}$ locks onto a stable plateau $1 - \lambda_2 \approx 0.0991$ ($3x+1$), $0.1011$ ($3x-1$), $0.1609$ ($3x+5$), $0.1814$ ($5x+1$), giving strong numerical evidence (though not a proof) for an expander family and non-amenability.

2. **The sign-sensitive Collatz isometry $R_\infty := -3\,Q_\infty \in \operatorname{Aut}(\mathcal{T}_2)$:**
   - `[P]` **Exact sign-sensitive reformulation:** For every $n \in \mathbb{N}_{\ge 1}$, $n \in \mathcal{B}_1 \iff R_\infty(n) \in \mathbb{N}_{\ge 1} \iff R_\infty(n) \in \mathbb{Z}$. Hence the entire Collatz conjecture is equivalent to $R_\infty(\mathbb{N}_{\ge 1}) \subseteq \mathbb{N}_{\ge 1}$ (equivalently $R_\infty(\mathbb{N}_{\ge 1}) \subseteq \mathbb{Z}$). Over all of $\mathbb{Z}$, $\{n \in \mathbb{Z} : R_\infty(n) \in \mathbb{Z}\} = (\mathcal{B}_1 \cap \mathbb{N}_{\ge 1}) \sqcup \{0\} \sqcup (\mathcal{B}_{-1} \cap \mathbb{Z}_{<0})$, with $R_\infty(n) \ge 0$ always and $3 \mid R_\infty(n) \iff n \le 0$. Unlike $\overline{\mathcal{G}_{\mathrm{Col}}}$, this integrality test is **100% sign-sensitive**: on $3x-1$ at $n=5$, $-3 Q_\infty(5) = 9/7 \notin \mathbb{Z}$; on $3x+5$ at $n=19$, $-3 Q_\infty(19) = 21/31 \notin \mathbb{Z}$; on $5x+1$ at $n=13$, $-3 Q_\infty(13) = 21/127 \notin \mathbb{Z}$.
   - `[P]` **Exact bit-length law & sharp growth:** For every $n \in \mathcal{B}_1$, $\lceil \log_2 R_\infty(n) \rceil = \tau_1^T(n)$ with zero $\pm 1$ error; for every $n \in \mathcal{B}_1 \setminus \{2^k\}$, $R_\infty(n) \in [\frac{5}{8} 2^{\tau_1^T(n)} + 3,\, 2^{\tau_1^T(n)} - 3]$ and $R_\infty(n) / n \ge 13/5$ with equality if and only if $n = 5 \cdot 2^a$ ($a \ge 0$).
   - `[P]` **Exact integer fixed points & iterated $R_\infty$-dynamics:** $\operatorname{Fix}(R_\infty) \cap \mathbb{Z} = \{0\} \cup \{2^k : k \ge 0\}$, and there are no nontrivial finite $R_\infty$-cycles inside $\mathbb{N}_{\ge 1}$. Under Collatz, $R_\infty: \mathbb{N}_{\ge 1} \hookrightarrow \mathbb{N}_{\ge 1}$ fixes every $2^k$ and pushes every other $n$ to infinity at least exponentially ($n_{r+1} \ge \frac{13}{5} n_r$, and doubly exponentially on typical trajectories: $3 \to 23 \to 1643 \to 438934720583615 \to \text{247-bit}$).
   - `[P]` **Exact arithmetic characterization and fractal dimension of $R_\infty(\mathcal{B}_1)$:** For $M \in \mathbb{N}_{\ge 1}$ not a power of $2$, setting $m = \lceil \log_2 M \rceil$,
     $$M \in R_\infty(\mathcal{B}_1) \;\Longleftrightarrow\; m \ge 4,\; M \equiv (-1)^m \pmod 3,\; M > \tfrac{5}{8} 2^m,\; \text{and } 3^{\operatorname{wt}(u)} \mid \big(2^m - B(u)\big) \text{ for } u = \tfrac{2^m - M}{3},$$
     where $B(u) = \sum_{i=0}^{s-1} 2^{a_i} 3^{s-1-i}$ (divisibility automatically forces $2^m > B(u)$). Combined with the exact shortcut inverse-tree growth rate $4/3$, $R_\infty$ embeds $\mathcal{B}_1$ into a thin fractal subset of $\mathbb{N}_{\ge 1}$ of exact counting dimension $\lim_{M\to\infty} \frac{\log_2 \#(R_\infty(\mathcal{B}_1) \cap [1, M])}{\log_2 M} = \log_2(4/3) = 0.415037499\dots$.
   - `[P]` **$2$-adic dynamics of $R_\infty$:** $R_\infty$ obeys the exact wreath recursion $R_\infty = (R_\infty,\; T_1^{-2} R_\infty T_1^2 M_3)$, has signatures $s_j(R_\infty) = s_j(Q_\infty) = (0,0,1,1,\dots)$, sign $\operatorname{sgn}(R_n) = -1$ ($n \ge 3$), eventual order $\operatorname{ord}(R_n) = 2^{n-4}$ ($n \ge 6$), Assouad and Hausdorff dimension $\dim_A(\operatorname{Fix}(R_\infty)) = 0$, and elementary superlinear fixed-prefix growth $\liminf_{n\to\infty} |\operatorname{Fix}(R_n)| / (n \log_2 n) \ge 1$ via the family $z \equiv 5 \pmod 8$.
   - `[R]` **Honest barrier assessment:** Neither $\mathcal{G}_{\mathrm{Col}}$ (sign-blind in its finite pro-$2$ quotients through $n=8$) nor $R_\infty$ (whose integrality test requires the full infinite $2$-adic expansion, equivalently backward-tree coverage of $\mathbb{N}_{\ge 1}$ by a set of dimension $\log_2(4/3)$) bypasses the global archimedean barrier of the Collatz conjecture.

---

## Part I. The Self-Similar Collatz Group $\mathcal{G}_{\mathrm{Col}} = \langle Q_\infty, M_3, T_1 \rangle \le \operatorname{Aut}(\mathcal{T}_2)$

### 1.1 `[P]` Conventions, Wreath Recursion, and Infinite-State Property

Identify $\mathbb{Z}_2$ with the boundary $\partial \mathcal{T}_2 = \{0,1\}^{\mathbb{N}}$ via low-bit-first expansion $x = \sum_{j=0}^\infty x_j 2^j$. Every $2$-adic isometry $g \in \operatorname{Aut}(\mathcal{T}_2)$ decomposes uniquely at level $1$ as
$$g(2y + \epsilon) = \pi_g(\epsilon) + 2\, g|_\epsilon(y), \qquad \epsilon \in \{0,1\},\; y \in \mathbb{Z}_2,$$
where $\pi_g \in S_2 = \{\mathrm{id}, \sigma\}$ is the root permutation ($\sigma(\epsilon) = 1 - \epsilon$) and $g|_0, g|_1 \in \operatorname{Aut}(\mathcal{T}_2)$ are the level-1 sections. We write $g = \pi_g(g|_0, g|_1)$, omitting $\mathrm{id}$ when $\pi_g = \mathrm{id}$. Under left-action composition $(f \circ g)(x) = f(g(x))$,
$$\pi_f(f|_0, f|_1) \circ \pi_g(g|_0, g|_1) = (\pi_f \pi_g)\big(f|_{\pi_g(0)} \circ g|_0,\; f|_{\pi_g(1)} \circ g|_1\big).$$
For any odd integers $q \ge 3$ and $d$, put $b := (q-1)/2$ and $c := (q+d)/2$, so the shortcut map $T_{q,d}$ satisfies $T_{q,d}(2y) = y$ and $T_{q,d}(2y+1) = qy + c$. The parity-encoding automorphism is $Q_\infty^{(q,d)}(x) = \sum_{j=0}^\infty (T_{q,d}^j(x) \bmod 2) 2^j$. Denote $T_1(x) = x+1$ and $M_q(x) = qx$, and let $\mathcal{G}_{q,d} := \langle Q_\infty^{(q,d)}, M_q, T_1 \rangle \le \operatorname{Aut}(\mathcal{T}_2)$ (writing $\mathcal{G}_{\mathrm{Col}} := \mathcal{G}_{3,1}$).

**Proposition 1.1 (Exact Wreath Recursion, Fractality, and Infinite-State Nucleus).**
1. The three generators satisfy the exact level-1 recursions:
   $$T_1 = \sigma(\mathrm{id},\, T_1), \qquad M_q = (M_q,\, T_1^b M_q), \qquad Q_\infty^{(q,d)} = \big(Q_\infty^{(q,d)},\; Q_\infty^{(q,d)} T_1^c M_q\big).$$
   In particular, $\mathcal{G}_{q,d}$ is **self-similar** and **level-transitive** (since $T_1$ acts transitively on $\mathbb{Z}/2^n\mathbb{Z}$ for every $n \ge 1$).
2. The level-1 stabilizer $\mathrm{Stab}_{\mathcal{G}_{q,d}}(1)$ projects **surjectively** onto $\mathcal{G}_{q,d}$ on both coordinates ($\pi_0, \pi_1: \mathrm{Stab}_{\mathcal{G}_{q,d}}(1) \twoheadrightarrow \mathcal{G}_{q,d}$), i.e., $\mathcal{G}_{q,d}$ is **fractal (recurrent)**.
3. While $T_1$ is a $2$-state transducer ($\{\mathrm{id}, T_1\}$) and $M_3$ is a $3$-state transducer ($\{M_3, T_1 M_3, T_1^2 M_3\}$), the generator $Q_\infty^{(q,d)}$ is **infinite-state**; hence $\mathcal{G}_{q,d}$ is **not a finite-state automaton group**.

*Proof.*
(1) Direct evaluation: $T_1(2y)=1+2y$, $T_1(2y+1)=2(y+1)$; $M_q(2y)=2(qy)$, $M_q(2y+1)=1+2(qy+b)$; $Q_\infty(2y)=2Q_\infty(y)$, $Q_\infty(2y+1)=1+2Q_\infty(T_{q,d}(2y+1))=1+2Q_\infty(qy+c)$.
(2) We have $T_1^2 = (T_1, T_1)$, $M_q = (M_q, T_1^b M_q)$, and $Q_\infty = (Q_\infty, Q_\infty T_1^c M_q)$ all in $\mathrm{Stab}_{\mathcal{G}_{q,d}}(1)$, so $\pi_0(\mathrm{Stab}_{\mathcal{G}_{q,d}}(1)) \supseteq \langle T_1, M_q, Q_\infty \rangle = \mathcal{G}_{q,d}$. For any $(a,b) \in \mathrm{Stab}(1)$, conjugation by $T_1 = \sigma(\mathrm{id}, T_1)$ yields
$$T_1 (a, b) T_1^{-1} = \big(T_1 b T_1^{-1},\; a\big),$$
so $\pi_1(\mathrm{Stab}_{\mathcal{G}_{q,d}}(1)) = \pi_0(\mathrm{Stab}_{\mathcal{G}_{q,d}}(1)) = \mathcal{G}_{q,d}$.
(3) For $M_3$, sections of $T_1^k M_3$ ($k=0,1,2$) are $(M_3, T_1 M_3)$, $(M_3, T_1^2 M_3)$, and $(T_1 M_3, T_1^2 M_3)$ (3 states). By induction on $m$, the section of $Q_\infty^{(q,d)}$ at any prefix $u \in \{0,1\}^m$ is
$$Q_\infty^{(q,d)}\big|_u = Q_\infty^{(q,d)} \circ T_1^{T_{q,d}^m(u)} \circ M_q^{K_m(u)},$$
where $K_m(u)$ counts odd steps in the first $m$ iterates. Along $u = 1^m$, $K_m(1^m) = m$, and the affine maps $(Q_\infty^{(q,d)})^{-1} \circ Q_\infty^{(q,d)}|_{1^m} = T_1^{T^m(1^m)} M_q^m$ have pairwise distinct slopes $q^m$ in $\mathbb{Z}_2^\times$, hence are pairwise distinct automorphisms for all $m \ge 0$. $\square$

*Remark (Carry-free control $\mathcal{G}_{\mathrm{CF}}$).* Over $\mathbb{F}_2[[t]]$ with $T_1^{\mathrm{CF}}(x) = x + 1$, $M_{1+t}(x) = (1+t)x$, and conditional shortcut $T_{\mathrm{CF}}(tx) = x$, $T_{\mathrm{CF}}(tx+1) = (1+t)x + 1$, the recursions are $T_1^{\mathrm{CF}} = \sigma(\mathrm{id}, \mathrm{id})$, $M_{1+t} = (M_{1+t}, T_1^{\mathrm{CF}} M_{1+t})$, and $Q_{\mathrm{CF}} = (Q_{\mathrm{CF}}, Q_{\mathrm{CF}} T_1^{\mathrm{CF}} M_{1+t})$. Again $Q_{\mathrm{CF}}$ is infinite-state because $(1+t)^m$ are distinct in $\mathbb{F}_2[[t]]^\times$.

---

### 1.2 `[P]` Weak Branching, Explicit Rigid Stabilizers, and Non-Solvability

For $g \in \operatorname{Aut}(\mathcal{T}_2)$, let $s_j(g) \in \mathbb{F}_2$ be the XOR sum of all vertex switches of $g$ at depth $j \ge 0$. Then $s_j: \operatorname{Aut}(\mathcal{T}_2) \to \mathbb{F}_2$ is a group homomorphism, and $s_j(g) = s_{j-1}(g|_0) + s_{j-1}(g|_1)$ for $j \ge 1$. Recall that $g \in \operatorname{Aut}(\mathcal{T}_2)$ is **level-transitive (an ergodic odometer)**, conjugate in $\operatorname{Aut}(\mathcal{T}_2)$ to $T_1$, if and only if $s_j(g) = 1$ for all $j \ge 0$ (Bass–Otero-Espinar–Rockmore–Tresser; Anashin–Khrennikov–Yurova). In that case its centralizer in $\operatorname{Aut}(\mathcal{T}_2)$ is the abelian pro-$2$ closure $C_{\operatorname{Aut}(\mathcal{T}_2)}(g) = \overline{\langle g \rangle} \cong \mathbb{Z}_2$.

For a vertex $w \in \{0,1\}^k$, the **rigid vertex stabilizer** $\operatorname{Rist}_G(w)$ is the subgroup of $G$ fixing every vertex outside the subtree rooted at $w$. A level-transitive group $G \le \operatorname{Aut}(\mathcal{T}_2)$ is **weakly branch** if $\operatorname{Rist}_G(w) \ne \{\mathrm{id}\}$ for every $w \in \{0,1\}^*$.

**Theorem 1.2 (Explicit Level-1 Rigid Stabilizer and Weak Branching of $\mathcal{G}_{q,d}$).**
Let $q \ge 3$ and $d$ be odd integers with $b = (q-1)/2$ and $c = (q+d)/2$. Define the explicit word
$$u_{q,d} \;:=\; M_q\, T_1^{-1}\, (Q_\infty^{(q,d)})^{-1}\, T_1\, Q_\infty^{(q,d)}\, T_1^{2c} \;\in\; \mathcal{G}_{q,d}.$$
1. **Exact level-1 decomposition:** In $\operatorname{Aut}(\mathcal{T}_2)$ (to all depths), $u_{q,d}$ fixes the entire even subtree pointwise:
   $$u_{q,d} = (\mathrm{id},\; v_{q,d}) \in \operatorname{Rist}_{\mathcal{G}_{q,d}}(1), \qquad v_{q,d} = T_1^b M_q\, T_1^{-1} (Q_\infty^{(q,d)})^{-1} T_1 Q_\infty^{(q,d)}\, T_1^{(q+1)c} M_q.$$
2. **Exact signature law of $v_{q,d}$:** For every $j \ge 0$, $s_j(v_{q,d}) = b \bmod 2$. In particular, whenever $q \equiv 3 \pmod 4$ (including $3x+1, 3x-1, 3x+5$), $v_{q,d}$ is an **ergodic odometer** ($s_j(v_{q,d}) = 1$ for all $j \ge 0$), whereas for $q \equiv 1 \pmod 4$ (including $5x+1$), $s_j(v_{q,d}) = 0$ for all $j \ge 0$.
3. **Weak branching (for $3x+1, 3x-1, 3x+5$, and every $q \equiv 3 \pmod 4$ with non-abelian $L$):** Let $L := \{h \in \mathcal{G}_{q,d} : (\mathrm{id}, h) \in \mathcal{G}_{q,d}\}$. For $(q,d) \in \{(3,1), (3,-1), (3,5)\}$:
   - $L \trianglelefteq \mathcal{G}_{q,d}$ is non-abelian, witnessed explicitly by $[v_{q,d},\, M_3 v_{q,d} M_3^{-1}] \not\equiv \mathrm{id} \pmod{16}$;
   - $C_{\mathcal{G}_{q,d}}(L) = \{\mathrm{id}\}$;
   - $\mathcal{G}_{q,d}$ is **weakly branch**: $\operatorname{Rist}_{\mathcal{G}_{q,d}}(w)$ is infinite and non-abelian for every vertex $w \in \{0,1\}^*$.
4. **Consequences for $\mathcal{G}_{\mathrm{Col}}$:** $\mathcal{G}_{\mathrm{Col}}$ is neither solvable nor virtually solvable, has unbounded derived length on its finite quotients $G_n$, and contains an infinite direct sum $\bigoplus_{k \ge 1} \operatorname{Rist}_{\mathcal{G}_{\mathrm{Col}}}(0^k 1)$ of non-abelian subgroups.

*Proof.*
(1) Evaluate $u_{q,d}$ on $2y \in 2\mathbb{Z}_2$:
$$2y \xrightarrow{T_1^{2c}} 2(y+c) \xrightarrow{Q_\infty} 2Q_\infty(y+c) \xrightarrow{T_1} 1+2Q_\infty(y+c) \xrightarrow{Q_\infty^{-1}} 1+2(y/q) \xrightarrow{T_1^{-1}} 2(y/q) \xrightarrow{M_q} 2y,$$
using $Q_\infty(2z+1) = 1 + 2Q_\infty(qz+c)$ at $z = y/q \in \mathbb{Z}_2$ (valid since $q \in \mathbb{Z}_2^\times$). On $2y+1$:
$$2y+1 \xrightarrow{T_1^{2c}} 2(y+c)+1 \xrightarrow{Q_\infty} 1 + 2Q_\infty(qy + (q+1)c) \xrightarrow{T_1} 2T_1 Q_\infty(qy + (q+1)c)$$
$$\xrightarrow{Q_\infty^{-1}} 2 Q_\infty^{-1} T_1 Q_\infty(qy + (q+1)c) \xrightarrow{T_1^{-1}} 1 + 2 T_1^{-1} Q_\infty^{-1} T_1 Q_\infty(qy + (q+1)c) \xrightarrow{M_q} 1 + 2 v_{q,d}(y).$$
(2) Because $s_j$ is a homomorphism into $\mathbb{F}_2$, pairs $(M_q, M_q)$, $(Q_\infty^{-1}, Q_\infty)$, $(T_1^{-1}, T_1)$ cancel, and $(q+1)c$ is even so $s_j(T_1^{(q+1)c}) = 0$, leaving $s_j(v_{q,d}) = s_j(T_1^b) = b \bmod 2$ for every $j \ge 0$.
(3) Write $G = \mathcal{G}_{q,d}$. By Proposition 1.1(2), $\pi_1: \mathrm{Stab}_G(1) \twoheadrightarrow G$ is surjective, so $L \trianglelefteq G$: for any $g \in G$, choosing $(a,g) \in \mathrm{Stab}_G(1)$ gives $(a,g)(\mathrm{id}, h)(a,g)^{-1} = (\mathrm{id}, g h g^{-1}) \in G$. Conjugation by $T_1$ sends $(\mathrm{id}, L)$ to $(T_1 L T_1^{-1}, \mathrm{id}) = (L, \mathrm{id})$, hence $L \times L \subseteq G$. Since $v_{q,d} \in L$, we have $M_3 v_{q,d} M_3^{-1} \in L$, and direct finite evaluation (`front1_group.c`) shows $[v_{q,d}, M_3 v_{q,d} M_3^{-1}] \not\equiv \mathrm{id} \pmod{16}$, so $L$ is non-abelian.

We next prove $A := C_G(L) = \{\mathrm{id}\}$. Clearly $A \trianglelefteq G$. Suppose for contradiction that $A \ne \{\mathrm{id}\}$. Since $v := v_{q,d} \in L$ is an ergodic odometer, $A \le C_{\operatorname{Aut}(\mathcal{T}_2)}(v) = \overline{\langle v \rangle} \cong \mathbb{Z}_2$. Every nontrivial element $a = v^\alpha \in \overline{\langle v \rangle}$ ($\alpha \in \mathbb{Z}_2 \setminus \{0\}$) has a well-defined finite valuation $m(a) := v_2(\alpha) \ge 0$, which means $a$ fixes every vertex at depth $m(a)$ and acts as an odometer on every subtree at depth $m(a)$; in particular, **no nontrivial element of $A$ fixes the entire even subtree**.
- If $a \in A \setminus \{\mathrm{id}\}$ has $m(a) \ge 1$, then $a = (a|_0, a|_1)$ fixes level $1$. For every $x \in L$, $(\mathrm{id}, x) \in G$, so $[(\mathrm{id}, x), a] = (\mathrm{id}, [x, a|_1]) \in A$ (by normality of $A$) fixes the entire even subtree, forcing $[x, a|_1] = \mathrm{id}$. Thus $a|_1 \in C_G(L) = A$ with $m(a|_1) = m(a) - 1 < m(a)$.
- Descending to $m = 0$ yields $a' = \sigma(a'_0, a'_1) \in A \setminus \{\mathrm{id}\}$. Then $[(\mathrm{id}, v), a'] = (\mathrm{id}, v)(a'_1 v^{-1} (a'_1)^{-1}, \mathrm{id}) = (a'_1 v^{-1} (a'_1)^{-1},\, v) \in A$ fixes level $1$ and has odd section $v$ (so $m = 1$). Applying the descent step once more yields $v \in A = C_G(L)$, hence $L \le C_{\operatorname{Aut}(\mathcal{T}_2)}(v) = \overline{\langle v \rangle}$ is abelian, contradicting non-abelianness of $L$. Therefore $C_G(L) = \{\mathrm{id}\}$.

Finally, we prove $\operatorname{Rist}_G(w) \ne \{\mathrm{id}\}$ for every $w \in \{0,1\}^k$ by induction on $k$ (by level-transitivity, it suffices to prove $\operatorname{Rist}_G(1^k) \ne \{\mathrm{id}\}$). Base $k=1$: $u_{q,d} \in \operatorname{Rist}_G(1) \setminus \{\mathrm{id}\}$. Inductive step: let $g \in \operatorname{Rist}_G(1^k) \setminus \{\mathrm{id}\}$, with nontrivial section $h := g|_{1^k} \in G$. By induction on fractality, $\pi_{1^k}: \mathrm{Stab}_G(1^k) \twoheadrightarrow G$ is surjective.
- If $h$ swaps the two children of $1^k$, write $h = \sigma(h_0, h_1)$, pick $a \in \mathrm{Stab}_G(1^k)$ with $a|_{1^k} = (\mathrm{id}, v)$, and replace $g$ by $g' := [a, g] \in \operatorname{Rist}_G(1^k)$, whose section at $1^k$ is $(h_1 v^{-1} h_1^{-1}, v) \in \mathrm{Stab}_G(1)$ with nontrivial odd section $v$.
- Thus we may assume $g \in \operatorname{Rist}_G(1^k)$ has $g|_{1^k} = (h_0, h_1)$ with $h_1 \ne \mathrm{id}$ (conjugating inside $\mathrm{Stab}_G(1^k)$ by a lift of $T_1$ if $h_1 = \mathrm{id}$ and $h_0 \ne \mathrm{id}$). Since $C_G(L) = \{\mathrm{id}\}$, there exists $x \in L$ with $[x, h_1] \ne \mathrm{id}$. Pick $b \in \mathrm{Stab}_G(1^k)$ with $b|_{1^k} = (\mathrm{id}, x) \in G$. Then $[b, g] \in \operatorname{Rist}_G(1^k)$ has section $[(\mathrm{id}, x), (h_0, h_1)] = (\mathrm{id}, [x, h_1]) \ne \mathrm{id}$ at $1^k$, so $[b, g] \in \operatorname{Rist}_G(1^{k+1}) \setminus \{\mathrm{id}\}$.

Since $\operatorname{Rist}_G(w)$ contains $\operatorname{Rist}_G(w 0^m 1)$ for all $m \ge 0$ (which commute and are nontrivial), every $\operatorname{Rist}_G(w)$ is infinite; in fact, since $\operatorname{Rist}_G(w) \ne \{\mathrm{id}\}$ is normal in $\mathrm{Stab}_G(w)$ and $C_G(L) = \{\mathrm{id}\}$ forbids nontrivial abelian rigid stabilizers (the same argument gives non-commuting pairs inside $\operatorname{Rist}_G(w)$), every $\operatorname{Rist}_G(w)$ is non-abelian.
(4) The subtrees rooted at $0^k 1$ ($k \ge 1$) are pairwise disjoint, so $\langle \operatorname{Rist}_G(0^k 1) : k \ge 1 \rangle = \bigoplus_{k \ge 1} \operatorname{Rist}_G(0^k 1)$ is an infinite direct sum of non-abelian subgroups. Any weakly branch group is non-solvable and not virtually solvable (a finite-index subgroup still intersects $\operatorname{Rist}_G(w)$ nontrivially at all $w$, producing arbitrarily deep iterated commutators). $\square$

*Remark on $5x+1$.* `[C]` For $5x+1$ ($q=5, b=2$), $u_{5,1} = M_5 T_1^{-1} Q_\infty^{-1} T_1 Q_\infty T_1^6 = (\mathrm{id}, v_{5,1}) \in \operatorname{Rist}_{\mathcal{G}_{5,1}}(1)$ still witnesses a non-abelian level-1 rigid stabilizer ($[v_{5,1}, Q_\infty v_{5,1} Q_\infty^{-1}] \not\equiv \mathrm{id} \pmod{32}$), though $s_j(v_{5,1}) = 0$ for all $j \ge 0$ so $v_{5,1}$ is not an odometer; establishing $C_{\mathcal{G}_{5,1}}(L_{5,1}) = \{\mathrm{id}\}$ for $5x+1$ is left open (`[H]`).

---

### 1.3 `[P][C]` Portrait Invariant, Finite-Level Quotient Orders, and Hausdorff Dimension Bounds

Let $W_n = \operatorname{Aut}(\mathcal{T}_2)|_n$ be the Sylow $2$-subgroup of $S_{2^n}$, of order $|W_n| = 2^{2^n - 1}$. Let $G_n := \mathcal{G}|_n \le W_n$, let $K_n := \ker(W_n \to W_{n-1}) \cong \mathbb{F}_2^{2^{n-1}}$, and let $N_n := G_n \cap K_n = \ker(G_n \to G_{n-1})$, with codimension $c_n := 2^{n-1} - \dim_{\mathbb{F}_2}(N_n)$.

**Theorem 1.3 (Monotonicity, Two-Bit Portrait Law, and Nowhere-Density of $\overline{\mathcal{G}_{\mathrm{Col}}}$).**
1. **Self-similar monotonicity:** For every self-similar subgroup $\mathcal{G} \le \operatorname{Aut}(\mathcal{T}_2)$, the embedding $N_{n+1} \hookrightarrow N_n \times N_n$ via $g \mapsto (g|_0, g|_1)$ implies $\dim_{\mathbb{F}_2}(N_{n+1}) \le 2 \dim_{\mathbb{F}_2}(N_n)$, hence $c_{n+1} \ge 2 c_n$. Setting $\Delta_n := c_n - 2 c_{n-1} \ge 0$, the Hausdorff dimension of the pro-$2$ closure $\overline{\mathcal{G}}$ in $\operatorname{Aut}(\mathcal{T}_2)$ exists as a limit and obeys
   $$\dim_H(\overline{\mathcal{G}}) = \lim_{n \to \infty} \frac{\log_2 |G_n|}{2^n - 1} = \lim_{n \to \infty} \frac{\dim N_n}{2^{n-1}} = 1 - \sum_{k=1}^\infty \frac{\Delta_k}{2^{k-1}} \;\le\; \frac{\dim N_m}{2^{m-1}} \qquad \forall\, m \ge 1.$$
2. **Exact two-bit symmetric portrait law (analytic upper bound $\le 3/4$):** Define $\alpha, \beta: \mathbb{F}_2^3 \to \mathbb{F}_2$ by $\alpha(x_0, x_1, x_2) = x_0 + x_2$ and $\beta(x_0, x_1, x_2) = x_0 + x_1$, and $v(g) := (s_0(g), s_1(g), s_2(g))$. Then for **every** $g \in \mathcal{G}_{\mathrm{Col}}$ (and every $g \in \mathcal{G}_{3,-1}, \mathcal{G}_{3,5}, \mathcal{G}_{\mathrm{CF}}$) and every vertex $w \in \{0,1\}^*$,
   $$\alpha\big(v(g|_{w0})\big) = \beta\big(v(g|_{w1})\big) \qquad \text{and} \qquad \alpha\big(v(g|_{w1})\big) = \beta\big(v(g|_{w0})\big).$$
   Consequently $\overline{\mathcal{G}_{\mathrm{Col}}}$ lies inside the proper closed self-similar subgroup $\mathcal{K} \subsetneq \operatorname{Aut}(\mathcal{T}_2)$ cut out by these hereditary relations, which satisfies $\Delta_4(\mathcal{K}) = 2$ and $\dim_H(\mathcal{K}) = 3/4$.

*Proof.*
(1) Any $g \in N_{n+1}$ fixes level $n \ge 1$, so $g = (g|_0, g|_1)$ with both sections fixing level $n-1$; by self-similarity $g|_0, g|_1 \in N_n$, giving an injection $N_{n+1} \hookrightarrow N_n \times N_n$. Telescoping $c_n/2^{n-1} - c_{n-1}/2^{n-2} = \Delta_n/2^{n-1}$ gives the exact series and monotonicity bound.
(2) Let $\mathcal{P}$ be the set of $g \in \operatorname{Aut}(\mathcal{T}_2)$ satisfying $\alpha(v(g|_0)) = \beta(v(g|_1))$ and $\alpha(v(g|_1)) = \beta(v(g|_0))$. Because $v$ is a homomorphism into $\mathbb{F}_2^3$, if $f, g \in \mathcal{P}$ and $h = f \circ g$, then:
- when $\pi_g = \mathrm{id}$, $\alpha(v(h|_0)) = \alpha(v(f|_0)) + \alpha(v(g|_0)) = \beta(v(f|_1)) + \beta(v(g|_1)) = \beta(v(h|_1))$, and symmetrically for $h|_1$;
- when $\pi_g = \sigma$, $\alpha(v(h|_0)) = \alpha(v(f|_1)) + \alpha(v(g|_0)) = \beta(v(f|_0)) + \beta(v(g|_1)) = \beta(v(h|_1))$, and symmetrically for $h|_1$.
Thus $\mathcal{P}$ is a closed subgroup of $\operatorname{Aut}(\mathcal{T}_2)$, and its maximal self-similar subgroup $\mathcal{K} = \{g \in \operatorname{Aut}(\mathcal{T}_2) : g|_w \in \mathcal{P}\ \forall w\}$ is closed and self-similar. Checking the three generators of $\mathcal{G}_{\mathrm{Col}}$ (using $s(T_1)=(1,1,1,\dots)$, $s(M_3)=(0,1,1,\dots)$, $s(Q_\infty)=(0,0,1,1,\dots)$):
- $T_1$: $v(T_1|_0)=(0,0,0), v(T_1|_1)=(1,1,1)$; $\alpha(0,0,0)=0=\beta(1,1,1)$ and $\alpha(1,1,1)=0=\beta(0,0,0)$.
- $M_3$: $v(M_3|_0)=(0,1,1), v(M_3|_1)=(1,0,0)$; $\alpha(0,1,1)=1=\beta(1,0,0)$ and $\alpha(1,0,0)=1=\beta(0,1,1)$.
- $Q_\infty$: $v(Q_\infty|_0)=(0,0,1), v(Q_\infty|_1)=(0,1,0)$; $\alpha(0,0,1)=1=\beta(0,1,0)$ and $\alpha(0,1,0)=0=\beta(0,0,1)$.
By self-similarity of $\mathcal{G}_{\mathrm{Col}}$, every section of every element lies in $\mathcal{P}$, so $\overline{\mathcal{G}_{\mathrm{Col}}} \subseteq \mathcal{K}$. At depth $n=4$, the two equations at $w=\emptyset$ constrain the even-subtree and odd-subtree depth-3 switch sums independently, giving $\dim(\mathcal{K}|_4 \cap K_4) = 8 - 2 = 6$ and $\dim_H(\mathcal{K}) = 6/8 = 3/4$. The identical check holds for $3x-1$, $3x+5$, and $\mathrm{CF}$. $\square$

**[C] Exact Finite-Level Quotient Orders ($n = 1 \dots 9$) and Tightened Hausdorff-Dimension Bounds.**
Exact deterministic Schreier–Sims (`front1_group.c`) for $n = 1 \dots 8$, paired with certified word-generation lower bounds matching the self-similarity upper bound $\dim N_9 \le 2 \dim N_8 = 172$ at $n = 9$, gives:

| Rule | $n=1$ | $n=2$ | $n=3$ | $n=4$ | $n=5$ | $n=6$ | $n=7$ | $n=8$ | $n=9$ | Exact $\dim_H$ upper bound |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $W_n$ (ambient) | $1$ | $3$ | $7$ | $15$ | $31$ | $63$ | $127$ | $255$ | $511$ | $1.000000$ |
| $3x+1, 3x-1, 3x+5, \mathrm{CF}$ ($\log_2\|G_n\|$) | $1$ | $3$ | $7$ | $13$ | $25$ | $47$ | $90$ | $176$ | $348$ | $\le 43/64 = 0.671875$ |
| $\dim N_n$ ($3x+1,3x-1,3x+5,\mathrm{CF}$) | $1$ | $2$ | $4$ | $6$ | $12$ | $22$ | $43$ | $86$ | $172$ | — |
| $\Delta_n = c_n - 2 c_{n-1}$ | $0$ | $0$ | $0$ | $2$ | $0$ | $2$ | $1$ | $0$ | $0$ | — |
| Goursat index $I_n = \log_2\|G_{n-1}/L_n\|$ | — | $0$ | $0$ | $2$ | $2$ | $4$ | $5$ | $5$ | $5$ | — |
| $5x+1$ ($\log_2\|G_n\|$) | $1$ | $3$ | $5$ | $8$ | $14$ | $24$ | $43$ | $81$ | $\ge 155$ | $\le 19/64 = 0.296875$ |
| $\dim N_n$ ($5x+1$) | $1$ | $2$ | $2$ | $3$ | $6$ | $10$ | $19$ | $38$ | $\ge 74$ | — |
| $\Delta_n$ ($5x+1$) | $0$ | $0$ | $2$ | $1$ | $0$ | $2$ | $1$ | $0$ | $\le 2$ | — |

**[C] Rigid Stabilizer Depths, Literal Equality Across $3x+d$, and Derived Series Split vs CF.**
1. **Literal equality of finite quotients:** Because $Q_\infty^{(3,d)}(dx) = Q_\infty^{(3,1)}(x)$ implies $Q_\infty^{(3,d)} = Q_\infty^{(3,1)} M_d^{-1}$, testing membership of $M_{-1}$ and $M_5$ in $G_n(3x+1)$ directly certifies (`front1_group.c`) that
   $$M_{-1},\, M_5 \in G_n(3x+1) \quad \Longrightarrow \quad G_n(3x+1) = G_n(3x-1) = G_n(3x+5) \quad \text{as identical subgroups of } W_n \text{ for all } 1 \le n \le 8.$$
2. **Non-isomorphism of $\mathcal{G}_{\mathrm{CF}}$ and $\mathcal{G}_{\mathrm{Col}}$ at $n=5$ (`verify_algebra.py`):** Exact derived series $\big(\log_2 |G_n^{(k)}|\big)_{k \ge 0}$:
   - Solvable affine $\langle T_1, M_3 \rangle$: $n=3: [4,2,0]$, $n=4: [6,3,0]$, $n=5: [8,4,0]$ (derived length $2$ forever).
   - $3x+1$ and $3x-1$: $n=3: [7,4,1,0]$ ($\mathrm{dl}=3$), $n=4: [13,10,5,0]$ ($\mathrm{dl}=3$), $n=5: [25,21,15,6,0]$ ($\mathrm{dl}=4$).
   - $5x+1$: $n=3: [5,2,0]$ ($\mathrm{dl}=2$), $n=4: [8,4,0]$ ($\mathrm{dl}=2$), $n=5: [14,9,3,0]$ ($\mathrm{dl}=3$).
   - $\mathrm{CF}$: $n=3: [7,4,1,0]$ ($\mathrm{dl}=3$), $n=4: [13,10,5,0]$ ($\mathrm{dl}=3$), $n=5: [25,21,14,4,0]$ ($\mathrm{dl}=4$).
3. **Rigid vertex stabilizer indices $I^{(k)}_n := \log_2 |G_{n-k}| - \log_2 |\operatorname{Rist}_{G_n}(1^k)|$ (`front1_group.c`, $n \le 8$):**
   - For $3x+1$: at $k=1$, $I_n^{(1)} = 0,0,2,2,4,5,5$ ($n=2\dots 8$); at $k=2$, $0,2,3,5,7,8$ ($n=3\dots 8$); at $k=3$, $1,2,4,5,7$ ($n=4\dots 8$); at $k=4$, $1,2,4,5$ ($n=5\dots 8$).
   - For $5x+1$: at $k=1$, $I_n^{(1)} = 0,2,3,3,5,6,6$ ($n=2\dots 8$); at $k=2$, $1,3,4,5,7,8$ ($n=3\dots 8$); at $k=3$, $1,3,4,6,8$; at $k=4$, $1,3,4,6$.
   - Note that at $n=10$, a randomized BSGS probe on $3x+1$ reached $\log_2 |G_{10}| \ge 690$ ($\dim N_{10} \ge 342$, $c_{10} \le 170$ vs $2 c_9 = 168$), leaving open whether $\Delta_{10} = 0$ or $2$.

---

### 1.4 `[C][H]` Schreier Graphs $\Gamma_n(\mathcal{G}_{\mathrm{Col}})$ and Spectral Gap Plateau

For each rule, let $\Gamma_n$ be the symmetric Schreier graph on $\mathbb{Z}/2^n\mathbb{Z}$ with respect to $S = \{T_1^{\pm 1}, M_q^{\pm 1}, Q_\infty^{\pm 1}\}$ (6-regular; 4-regular for $\langle T_1^{\pm 1}, M_3^{\pm 1}\rangle$). Let $1 - \lambda_2(\Gamma_n)$ be the spectral gap of the normalized adjacency operator $A / |S|$. Exact Lanczos tridiagonalization (`n = 3..12`) and new-eigenspace lazy power iteration (`n = 13..16`, `front1_schreier.c`) give:

| $n$ | $2^n$ | $\langle T_1, M_3\rangle$ | $3x+1$ | $3x-1$ | $3x+5$ | $5x+1$ | $\mathrm{CF}$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| $3$ | $8$ | $0.387628$ | $0.258418$ | $0.280563$ | $0.258418$ | $0.292893$ | $0.170503$ |
| $5$ | $32$ | $0.220267$ | $0.165700$ | $0.170577$ | $0.238984$ | $0.236328$ | $0.088824$ |
| $7$ | $128$ | $0.123272$ | $0.123731$ | $0.127263$ | $0.209674$ | $0.204176$ | $0.069643$ |
| $9$ | $512$ | $0.075742$ | $0.107354$ | $0.110072$ | $0.196409$ | $0.197400$ | $0.062128$ |
| $11$ | $2048$ | $0.051576$ | $0.100620$ | $0.103803$ | $0.178904$ | $0.188572$ | $0.059470$ |
| $12$ | $4096$ | $0.043422$ | $0.100021$ | $0.102828$ | $0.174832$ | $0.183433$ | $0.058326$ |
| $13$ | $8192$ | $0.037235$ | $0.099711$ | $0.101603$ | $0.169908$ | $0.184523$ | $0.058142$ |
| $14$ | $16384$ | $0.032600$ | $0.099760$ | $0.101684$ | $0.165617$ | $0.181594$ | $0.057749$ |
| $15$ | $32768$ | $0.028514$ | $0.099260$ | $0.101260$ | $0.162971$ | $0.181332$ | $0.057947$ |
| $16$ | $65536$ | $0.031193$ | $0.099107$ | $0.101079$ | $0.160937$ | $0.181445$ | $0.057448$ |

*(Note: at $n=16$ for $\langle T_1, M_3 \rangle$, 300 lazy-power iterations have not fully converged to the true decaying eigenvalue, whereas Lanczos through $n=12$ and $n=13\dots 15$ confirm steady decay toward $0$, as forced by amenability of $BS(1,3)$.)*

**[H] Open Group-Theoretic Questions.**
1. Is $\dim_H(\overline{\mathcal{G}_{\mathrm{Col}}}) > 0$, and is $\overline{\mathcal{G}_{\mathrm{Col}}}$ regular branch (or does $I_n$ diverge slowly)?
2. Do the Schreier graphs $\Gamma_n(\mathcal{G}_{\mathrm{Col}})$ form an expander family (which would prove non-amenability of $\mathcal{G}_{\mathrm{Col}}$)? Does $\mathcal{G}_{\mathrm{Col}}$ contain a non-abelian free group $F_2$?
3. Does $M_{-1} \in \overline{\mathcal{G}_{\mathrm{Col}}}$ hold at all depths $n \ge 1$ (making $\overline{\mathcal{G}_{3x+1}} = \overline{\mathcal{G}_{3x-1}} = \overline{\mathcal{G}_{3x+5}}$)?

---

## Part II. The Sign-Sensitive Collatz Isometry $R_\infty = -3\,Q_\infty \in \operatorname{Aut}(\mathcal{T}_2)$

### 2.1 `[P]` Exact Equivalence with the Collatz Conjecture and Sign-Sensitivity

Because $-3 \in \mathbb{Z}_2^\times$ is a $2$-adic unit, multiplication $M_{-3}(x) = -3x$ lies in $\operatorname{Aut}(\mathcal{T}_2)$, and hence
$$R_\infty \;:=\; M_{-3} \circ Q_\infty : \mathbb{Z}_2 \xrightarrow{\;\sim\;} \mathbb{Z}_2, \qquad R_\infty(x) = -3 \sum_{j=0}^\infty \big(T^j(x) \bmod 2\big)\,2^j$$
is a bijective $2$-adic isometry (an automorphism of $\mathcal{T}_2$). Let $\mathcal{B}_1 := \{n \in \mathbb{N}_{\ge 1} : \exists m \ge 0,\; T^m(n) = 1\}$ be the positive basin of the $\{1,2\}$ cycle, $\mathcal{B}_{-1} := \{n \in \mathbb{Z}_{<0} : \exists m \ge 0,\; T^m(n) = -1\}$, and $\tau_1^T(n) := \min\{m \ge 0 : T^m(n) = 1\}$ for $n \in \mathcal{B}_1$.

**Theorem 2.1 (Exact Sign-Sensitive Isometry Reformulation of the Collatz Conjecture).**
1. **Exact characterization on $\mathbb{N}_{\ge 1}$:** For every $n \in \mathbb{N}_{\ge 1}$,
   $$n \in \mathcal{B}_1 \;\Longleftrightarrow\; R_\infty(n) \in \mathbb{N}_{\ge 1} \;\Longleftrightarrow\; R_\infty(n) \in \mathbb{Z} \;\Longleftrightarrow\; R_\infty(n) \in \mathbb{Z}[1/2].$$
   In particular, the **Collatz conjecture** is equivalent to $R_\infty(\mathbb{N}_{\ge 1}) \subseteq \mathbb{N}_{\ge 1}$ (equivalently $R_\infty(\mathbb{N}_{\ge 1}) \subseteq \mathbb{Z}$).
2. **Exact characterization on all of $\mathbb{Z}$:**
   $$\{n \in \mathbb{Z} : R_\infty(n) \in \mathbb{Z}\} \;=\; (\mathcal{B}_1 \cap \mathbb{N}_{\ge 1}) \;\sqcup\; \{0\} \;\sqcup\; (\mathcal{B}_{-1} \cap \mathbb{Z}_{<0}).$$
   Whenever $n \in \mathbb{Z}$ satisfies $R_\infty(n) \in \mathbb{Z}$, we have $R_\infty(n) \ge 0$ (no integer maps to a negative integer); moreover, $R_\infty(n) = 0 \iff n = 0$, $R_\infty(n) \in 3\mathbb{N}_{\ge 1} \iff n \in \mathcal{B}_{-1} \cap \mathbb{Z}_{<0}$, and $R_\infty(n) \in \mathbb{N}_{\ge 1} \setminus 3\mathbb{N}_{\ge 1} \iff n \in \mathcal{B}_1$.

*Proof.*
First suppose $n \in \mathcal{B}_1$ with minimal hitting time $m = \tau_1^T(n) \ge 0$, and let $u_m(n) := \sum_{j=0}^{m-1} (T^j(n) \bmod 2) 2^j \in [0, 2^m - 1]$. Since $T^j(n)$ alternates $1,2,1,2,\dots$ for $j \ge m$, its parity tail is $(10)^\infty$, giving $Q_\infty(n) = u_m(n) + 2^m \sum_{r=0}^\infty 4^r = u_m(n) - 2^m/3$ in $\mathbb{Z}_2$, hence
$$R_\infty(n) = -3\,Q_\infty(n) = 2^m - 3\,u_m(n) \in \mathbb{Z}, \qquad R_\infty(n) \equiv 2^m \equiv (-1)^m \not\equiv 0 \pmod 3.$$
If $n = 2^m$, then $u_m(n) = 0$ and $R_\infty(2^m) = 2^m \in \mathbb{N}_{\ge 1}$. If $n \in \mathcal{B}_1 \setminus \{2^k\}$, then $n$ is not a power of $2$, so $T^{m-1}(n)$ must be the unique integer preimage $2$ of $1$; $T^{m-2}(n)$ must be $4$ (not $1$, by minimality of $m$); and $T^{m-3}(n)$ must be $8$ (since $(2\cdot 4 - 1)/3 = 7/3 \notin \mathbb{Z}$). Hence $m \ge 4$ and the three top bits $\epsilon_{m-3}, \epsilon_{m-2}, \epsilon_{m-1}$ of $u_m(n)$ are all $0$, while $u_m(n) \ge 1$ because $n$ has at least one odd iterate. Thus $1 \le u_m(n) \le 2^{m-3} - 1$, giving
$$\frac{5}{8}\,2^m + 3 \;\le\; R_\infty(n) \;\le\; 2^m - 3,$$
so in particular $R_\infty(n) \in \mathbb{N}_{\ge 1} \setminus 3\mathbb{N}_{\ge 1}$.

Conversely, suppose $n \in \mathbb{Z}$ satisfies $R_\infty(n) = M \in \mathbb{Z}$ (note $\mathbb{Z}_2 \cap \mathbb{Z}[1/2] = \mathbb{Z}$). Then $Q_\infty(n) = -M/3 \in \mathbb{Q}_{\mathrm{odd}}$ has reduced denominator $1$ or $3$.
- *Case $3 \mid M$:* $Q_\infty(n) \in \mathbb{Z} \subset \mathbb{Z}_2$ ends in either $0^\infty$ or $1^\infty$. Ending in $0^\infty$ means $T^j(n)$ is eventually even forever, forcing $T^{j_0}(n) = 0$, hence $n = 0$ (as $T^{-1}(0) \cap \mathbb{Z} = \{0\}$) and $R_\infty(0) = 0$. Ending in $1^\infty$ means $T^j(n)$ is odd for all $j \ge j_0$. On odd integers $T(x)+1 = \frac{3}{2}(x+1)$, so $v_2(T(x)+1) = v_2(x+1) - 1$; hence an infinite all-odd tail requires $v_2(T^{j_0}(n)+1) = \infty$, i.e., $T^{j_0}(n) = -1$. Thus $n \in \mathcal{B}_{-1}$. Since $T(\mathbb{N}_{\ge 1}) \subseteq \mathbb{N}_{\ge 1}$, we have $n \in \mathbb{Z}_{<0}$; letting $m \ge 0$ be minimal with $T^m(n) = -1$, $Q_\infty(n) = u_m(n) - 2^m \le -1$, so $R_\infty(n) = 3(2^m - u_m(n)) \in 3\mathbb{N}_{\ge 1}$.
- *Case $3 \nmid M$:* $Q_\infty(n) = -M/3$ has reduced denominator $3$. Since $\operatorname{ord}_3(2) = 2$, its $2$-adic expansion is eventually periodic of minimal period $2$, i.e., eventually $(10)^\infty$ or $(01)^\infty$. Because $Q_\infty$ conjugates $T$ to the binary shift $\sigma$ ($\sigma Q_\infty = Q_\infty T$) and is injective on $\mathbb{Z}_2$, the unique elements with parity words $(10)^\infty$ and $(01)^\infty$ are $1$ and $2$. Hence $T^m(n) = 1$ for some $m \ge 0$. Since $T(\mathbb{Z}_{\le 0}) \subseteq \mathbb{Z}_{\le 0}$, we must have $n \in \mathbb{N}_{\ge 1}$, so $n \in \mathcal{B}_1$. $\square$

**[C] Sign-sensitivity controls (`verify_algebra.py`):** Replacing $3x+1$ by $3x-1$, $3x+5$, or $5x+1$ destroys integrality of $-3 Q_\infty^{(q,d)}(n)$ immediately on small positive cycles:
- $3x-1$ at $n = 5$ (period $3$): $Q_\infty^{(3,-1)}(5) = -3/7 \implies -3 Q_\infty^{(3,-1)}(5) = 9/7 \notin \mathbb{Z}$; at $n = 17$ (period $11$): $-3 Q_\infty^{(3,-1)}(17) = 717/2047 \notin \mathbb{Z}$.
- $3x+5$ at $n = 19$ (period $5$): $Q_\infty^{(3,5)}(19) = -7/31 \implies -3 Q_\infty^{(3,5)}(19) = 21/31 \notin \mathbb{Z}$.
- $5x+1$ at $n = 13$ (period $7$): $Q_\infty^{(5,1)}(13) = -7/127 \implies -3 Q_\infty^{(5,1)}(13) = 21/127 \notin \mathbb{Z}$.

---

### 2.2 `[P]` Exact Bit-Length Law, Sharp Growth Bound, Integer Fixed Points, and Iterated Dynamics

**Theorem 2.2 (Exact Bit-Length Law, Sharp $13/5$ Ratio, and Integer Fixed Points of $R_\infty$).**
1. **Exact bit-length identity:** For **every** $n \in \mathcal{B}_1$,
   $$\big\lceil \log_2 R_\infty(n) \big\rceil \;=\; \tau_1^T(n).$$
2. **Sharp global ratio bound:** For **every** $n \in \mathcal{B}_1 \setminus \{2^k : k \ge 0\}$,
   $$\frac{R_\infty(n)}{n} \;\ge\; \frac{13}{5},$$
   with equality **if and only if** $n = 5 \cdot 2^a$ ($a \ge 0$). For every $n \in \mathcal{B}_1$ whose trajectory to $1$ takes at least $2$ odd steps, $R_\infty(n) / n > 45/8 = 5.625$.
3. **Complete integer fixed-point & cycle classification:**
   $$\operatorname{Fix}(R_\infty) \cap \mathbb{Z} = \{0\} \cup \{2^k : k \ge 0\},$$
   and $R_\infty$ has **no** periodic cycle of length $\ge 2$ contained in $\mathbb{N}_{\ge 1}$. Under the Collatz conjecture, for every $n \in \mathbb{N}_{\ge 1} \setminus \{2^k\}$, the iterated orbit $n_0 = n$, $n_{r+1} = R_\infty(n_r)$ stays in $\mathbb{N}_{\ge 1} \setminus \{2^k\}$ and diverges strictly monotonically with $n_r \ge (13/5)^r n_0$ for all $r \ge 0$.

*Proof.*
(1) If $n = 2^m$, $R_\infty(2^m) = 2^m$ and $\lceil \log_2 2^m \rceil = m = \tau_1^T(2^m)$. If $n \in \mathcal{B}_1 \setminus \{2^k\}$, the proof of Theorem 2.1 established $2^{m-1} < \frac{5}{8} 2^m + 3 \le R_\infty(n) \le 2^m - 3 < 2^m$ where $m = \tau_1^T(n) \ge 4$, hence $\lceil \log_2 R_\infty(n) \rceil = m$.
(2) Because $R_\infty(2^a n_0) = 2^a R_\infty(n_0)$, the ratio $R_\infty(n)/n$ depends only on the odd part $n_0 > 1$. Let $m = \tau_1^T(n_0) \ge 4$ and let $k \ge 1$ be the number of odd steps in $T^0(n_0), \dots, T^{m-1}(n_0)$.
- If $k = 1$, then $T(n_0) = (3n_0+1)/2 = 2^{m-1}$, so $n_0 = (2^m - 1)/3$ with $m = 2j \ge 4$, $u_m(n_0) = 1$, and $R_\infty(n_0) = 2^m - 3 = 3n_0 - 2$. Thus $R_\infty(n_0)/n_0 = 3 - 6/(2^{2j}-1) \ge 3 - 6/15 = 13/5$, with equality iff $j = 2$, i.e., $n_0 = 5$.
- If $k \ge 2$, then each even step divides by $2$ and each odd step multiplies by $(3x+1)/(2x) > 3/2$, so $1 = T^m(n_0) > (3/2)^k 2^{-(m-k)} n_0 = 3^k 2^{-m} n_0$, giving $n_0 < 2^m / 3^k \le 2^m / 9$. Meanwhile $R_\infty(n_0) > \frac{5}{8} 2^m$, so $R_\infty(n_0)/n_0 > \frac{45}{8} > \frac{13}{5}$.
(3) By Theorem 2.1(2), no $n < 0$ can satisfy $R_\infty(n) = n$ (since $R_\infty(n) \in \mathbb{Z} \implies R_\infty(n) \ge 0$), $0$ is fixed, and any $n \in \mathbb{N}_{\ge 1}$ with $R_\infty(n) = n$ lies in $\mathcal{B}_1$, where (2) excludes all $n \notin \{2^k\}$. Similarly, any finite cycle $\{n_0, \dots, n_{p-1}\} \subset \mathbb{N}_{\ge 1}$ under $R_\infty$ satisfies $R_\infty(n_i) = n_{i+1} \in \mathbb{N}_{\ge 1} \implies n_i \in \mathcal{B}_1$, which contradicts $R_\infty(x) > x$ on $\mathcal{B}_1 \setminus \{2^k\}$. Since $R_\infty$ is injective and fixes every $2^k$, any orbit starting outside $\{2^k\}$ never enters $\{2^k\}$ and grows by at least $13/5$ at each step. $\square$

**[C] Exhaustive verification & sample iterated orbits (`front2_r_inf.c`, `verify_algebra.py`):**
- Across all $n \in [1, 2^{20}]$: `21` power-of-two fixed points ($2^0 \dots 2^{20}$), `0` non-power-of-two fixed points, `0` failures of $\lceil \log_2 R_\infty(n) \rceil = \tau_1^T(n)$, `0` failures of $R_\infty(n)/n \ge 13/5$, and exactly `18` equality hits ($5 \cdot 2^a$ for $0 \le a \le 17$).
- Iterated $R_\infty$-orbits exhibit doubly exponential blowup (since $\log_2 R_\infty(n) = \tau_1^T(n) \approx 4.8188 \log_2 n$ on typical inputs):
  - $3 \to 23 \;(\tau=5) \to 1643 \;(\tau=11) \to 438{,}934{,}720{,}583{,}615 \;(\tau=49) \to \text{247-bit integer}$.
  - $5 \to 13 \;(\tau=4) \to 101 \;(\tau=7) \to 204{,}397 \;(\tau=18) \to \text{105-bit integer}$.
  - $7 \to 1595 \;(\tau=11) \to 438{,}360{,}956{,}975{,}279 \;(\tau=49) \to \text{285-bit integer}$.

---

### 2.3 `[P]` Exact Arithmetic Characterization and Fractal Dimension of $R_\infty(\mathcal{B}_1)$

For any finite nonnegative integer $u = \sum_{i=0}^{s-1} 2^{a_i}$ ($a_0 < \dots < a_{s-1}$, $s = \operatorname{wt}(u)$), define the Collatz parity sum $B(u) := \sum_{i=0}^{s-1} 2^{a_i} 3^{s-1-i}$ (with $B(0) = 0$).

**Theorem 2.3 (Exact Divisibility Characterization and Counting Dimension $\log_2(4/3)$ of $R_\infty(\mathcal{B}_1)$).**
1. **Exact membership test:** A positive integer $M \in \mathbb{N}_{\ge 1}$ belongs to $R_\infty(\mathcal{B}_1)$ **if and only if** either $M = 2^m$ ($m \ge 0$), or $m := \lceil \log_2 M \rceil \ge 4$, $M \equiv (-1)^m \pmod 3$, $M \ge \frac{5}{8} 2^m + 3$, and, setting $u := (2^m - M)/3 \in [1, 2^{m-3} - 1]$,
   $$3^{\operatorname{wt}(u)} \;\Big|\; \big(2^m - B(u)\big).$$
   Moreover, whenever $m \ge 4$ and $u \in [1, 2^{m-3} - 1]$ satisfy $3^{\operatorname{wt}(u)} \mid (2^m - B(u))$, positivity $2^m > B(u)$ holds **automatically**, and the unique preimage is $n = R_\infty^{-1}(M) = (2^m - B(u)) / 3^{\operatorname{wt}(u)} \in \mathcal{B}_1$.
2. **Exact dyadic counting identity and fractal dimension:** Writing $N_1(j) := \#\{n \in \mathcal{B}_1 : \tau_1^T(n) = j\}$ for the first-hit shortcut backward-tree count, every integer $m \ge 0$ satisfies the exact identity
   $$\#\big(R_\infty(\mathcal{B}_1) \cap [1, 2^m]\big) \;=\; \sum_{j=0}^m N_1(j).$$
   Invoking the unconditional shortcut inverse-tree exponential growth theorem $\lim_{j \to \infty} N_1(j)^{1/j} = 4/3$, the image $R_\infty(\mathcal{B}_1)$ has exact discrete logarithmic counting dimension
   $$\lim_{M \to \infty} \frac{\log_2 \#\big(R_\infty(\mathcal{B}_1) \cap [1, M]\big)}{\log_2 M} \;=\; \log_2\!\left(\frac{4}{3}\right) \;=\; 0.4150374992788438\dots$$

*Proof.*
(1) Necessity follows from Theorem 2.1: if $M = R_\infty(n)$ for $n \in \mathcal{B}_1 \setminus \{2^k\}$, then $m = \tau_1^T(n) = \lceil \log_2 M \rceil \ge 4$, $M = 2^m - 3 u_m(n) \equiv (-1)^m \pmod 3$ with $u = u_m(n) \in [1, 2^{m-3} - 1]$, and applying the exact shortcut iterate formula $1 = T^m(n) = (3^s n + B(u))/2^m$ gives $n = (2^m - B(u))/3^s \in \mathbb{N}_{\ge 1}$.
Conversely, suppose $m \ge 4$, $u \in [1, 2^{m-3}-1]$, and $n := (2^m - B(u))/3^s \in \mathbb{Z}$. Then by the inverse parity series $\Phi = Q_\infty^{-1}$, we have $\Phi(u - 2^m/3) = (2^m \cdot 1 - B(u))/3^s = n$, so $Q_\infty(n) = u - 2^m/3$ and $R_\infty(n) = 2^m - 3u = M$. In particular $T^m(n) = 1$, which immediately forces $n \ge 1$ (since $T(\mathbb{Z}_{\le 0}) \subseteq \mathbb{Z}_{\le 0}$ cannot reach $1$), proving automatic positivity $2^m > B(u)$. Finally, because $u < 2^{m-3}$, the three parity bits $\epsilon_{m-3}, \epsilon_{m-2}, \epsilon_{m-1}$ are all $0$, so $T^{m-3}(n) = 8, T^{m-2}(n) = 4, T^{m-1}(n) = 2, T^m(n) = 1$; since $\{1,2\}$ is forward-invariant under $T$, the orbit could not have visited $1$ before step $m$, so $\tau_1^T(n) = m$ and $M \in R_\infty(\mathcal{B}_1)$.
(2) By Theorem 2.2(1) and injectivity of $R_\infty$, $R_\infty(n) \le 2^m \iff \lceil \log_2 R_\infty(n) \rceil \le m \iff \tau_1^T(n) \le m$, proving the exact dyadic sum. For arbitrary real $M \ge 1$, putting $m = \lceil \log_2 M \rceil$ sandwiches $\#(R_\infty(\mathcal{B}_1) \cap [1, M])$ between $\sum_{j=0}^{m-1} N_1(j)$ and $\sum_{j=0}^m N_1(j)$; since $\lim_{j\to\infty} \frac{1}{j}\log_2 N_1(j) = \log_2(4/3)$, taking $\log_2$ and dividing by $\log_2 M = m + O(1)$ yields $\log_2(4/3)$. $\square$

**[C] Verification (`verify_algebra.py`, `front2_r_inf.c`):**
- Over all $m = 4 \dots 18$ (every $M \le 2^{18}$), the pure divisibility test $3^{\operatorname{wt}(u)} \mid (2^m - B(u))$ matches $R_\infty(\mathcal{B}_1)$ on all `481/481` elements with `0` mismatches and `0` nonpositive divisibility instances.
- Exact backward-tree enumeration through $m = 34$ yields $\#(R_\infty(\mathcal{B}_1) \cap [1, 2^{34}]) = 47{,}542$ ($N_1(34) = 11{,}878$, ratio $N_1(34)/N_1(33) = 11878/8902 = 1.3343 \approx 4/3$, $\log_2(47542)/34 = 0.45697 \searrow 0.41504$).

---

### 2.4 `[P][C]` $2$-Adic Tree Dynamics and Fixed-Point Structure of $R_\infty$

**Theorem 2.4 (Wreath Recursion, Eventual Order, Sign, and $2$-Adic Fixed Points of $R_\infty$).**
1. **Exact wreath recursion and signatures:**
   $$R_\infty = \big(R_\infty,\; T_1^{-2} R_\infty T_1^2 M_3\big), \qquad s_0(R_\infty) = s_1(R_\infty) = 0, \quad s_j(R_\infty) = 1\ \forall\, j \ge 2.$$
   Consequently $\operatorname{sgn}(R_n) = (-1)^{s_{n-1}(R_\infty)} = -1$ for all $n \ge 3$.
2. **Exact eventual order:** $\operatorname{ord}(R_n) = 2^{n-4}$ for all $n \ge 6$ (with initial values $1,1,2,4,4,4$ for $n=1\dots 6$).
3. **$2$-adic fixed-point asymptotics and dimension zero:**
   $$\liminf_{n \to \infty} \frac{|\operatorname{Fix}(R_n)|}{n \log_2 n} \;\ge\; 1, \qquad \log_2 |\operatorname{Fix}(R_n)| = O\!\left(\frac{n}{\log\log n}\right), \qquad \dim_A\big(\operatorname{Fix}(R_\infty)\big) = \dim_H\big(\operatorname{Fix}(R_\infty)\big) = 0.$$

*Proof.*
(1) $R_\infty(2y) = -3 Q_\infty(2y) = 2 R_\infty(y)$, and $R_\infty(2y+1) = -3(1 + 2 Q_\infty(3y+2)) = 1 + 2(-2 + R_\infty(3y+2)) = 1 + 2(T_1^{-2} R_\infty T_1^2 M_3)(y)$. Since $M_{-3} = (M_{-3}, T_1^{-2} M_{-3})$ and $s_j(T_1^{-2}) = 0$ for all $j$, induction gives $s_j(M_{-3}) = 0$ for all $j \ge 0$; hence $s_j(R_\infty) = s_j(M_{-3}) + s_j(Q_\infty) = s_j(Q_\infty)$.
(2) In the level-1 recursion $R_\infty = (R_\infty, T_1^{-2} R_\infty T_1^2 M_3)$, the depth-$1$ affine perturbations $T_1^{\pm 2}$ have zero depth-$1$ signature while $M_3$ has $s_1(M_3) = 1$. Hence the cycle-doubling parity criterion on a doubled cycle $B$ of parent length $l_0$ is $1 + l_0 \bmod 2$: two consecutive doublings starting from even length force all subsequent lifts to double forever (identical to the $Q_\infty$ lifting theorem). Exact computation (`front2_r_inf.c`) exhibits maximum cycle lengths $4, 8, 16$ at $n = 6, 7, 8$, locking $\operatorname{ord}(R_n) = 2^{n-4}$ for all $n \ge 6$.
(3) Upper bound & dimension zero: $R_\infty(x) = x \iff \Phi(-x/3) = x \iff \Phi(w) + 3w = 0$ for $w = -x/3$. Applying the uniform weighted-collision bound $\log_2 \#\{w \bmod 2^n : \Phi(w) - s_* w \equiv c_* \pmod{2^n}\} \ll n / \log\log n$ (valid uniformly for every odd unit $s_* \in \mathbb{Z}_2^\times$, here $s_* = -3$) immediately gives $\log_2 |\operatorname{Fix}(R_n)| = O(n / \log\log n)$ and Assouad dimension $0$.

Lower bound ($\ge n \log_2 n$): For any $r \ge 0$ and $y \in \mathbb{Z}_2$, since $T^{2r}(1) = 1$, $K_{2r}(1) = r$, and $Q_{2r}(1) = (4^r - 1)/3$, the block formula gives $Q_\infty(1 + 2^{2r} y) = (4^r-1)/3 + 2^{2r} Q_\infty(1 + 3^r y)$, hence
$$R_\infty(1 + 2^{2r} y) = 1 + 2^{2r}\big(R_\infty(1 + 3^r y) - 1\big).$$
Writing $z = 1 + 3^r y$, the fixed-prefix condition $R_\infty(1 + 2^{2r} y) \equiv 1 + 2^{2r} y \pmod{2^{2r+L+2}}$ is equivalent to $R_\infty(z) - 1 \equiv 3^{-r}(z-1) \pmod{2^{L+2}}$. Direct evaluation mod $32$ shows that for **every** $z \equiv 5 \pmod 8$, $v_2(z-1) = v_2(R_\infty(z)-1) = 2$ and $\frac{(z-1)/4}{(R_\infty(z)-1)/4} \equiv 3 \pmod 8 \in V_L := \langle 3 \bmod 2^L \rangle$ (order $2^{L-2}$ for $L \ge 3$). Hence for each $L \ge 3$ and each of the $2^{L-1}$ residue classes $z \equiv 5 \pmod 8$ modulo $2^{L+2}$, there is a unique $r_0(z) \in \{0, \dots, 2^{L-2} - 1\}$ with $\frac{(z-1)/4}{(R_\infty(z)-1)/4} \equiv 3^{r_0(z)} \pmod{2^L}$. For every $r \equiv r_0(z) \pmod{2^{L-2}}$ satisfying $0 \le 2r \le n - L - 2$, setting $a := n - L - 2 - 2r \ge 0$ yields a fixed residue $x = 2^a(1 + 2^{2r} y) \bmod 2^n$ of $R_n$. Moreover, $x \bmod 2^n$ determines $a = v_2(x)$, $2r+2 = v_2(x/2^a - 1)$, $L = n - a - 2r - 2$, and $z \bmod 2^{L+2}$ uniquely. Summing over all $z \equiv 5 \pmod 8 \pmod{2^{L+2}}$ gives at least $2^{L-1} \lfloor \frac{n-L-2}{2^{L-1}} \rfloor \ge n - L - 2 - 2^{L-1}$ distinct fixed points per $L$; summing over $3 \le L \le \lfloor \log_2 n \rfloor - 2$ gives $(1 - o(1)) n \log_2 n$. $\square$

**[C] Exact $2$-adic spectrum of $R_n$ vs $Q_n$ (`front2_r_inf.c`) and rational fixed points (`verify_algebra.py`):**

| $n$ | $1$ | $2$ | $3$ | $4$ | $5$ | $6$ | $7$ | $8$ | $10$ | $12$ | $14$ | $16$ | $18$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $|\operatorname{Fix}(R_n)|$ | $2$ | $4$ | $6$ | $8$ | $12$ | $18$ | $26$ | $32$ | $46$ | $68$ | $90$ | $112$ | $128$ |
| $|\operatorname{Fix}(Q_n)|$ | $2$ | $4$ | $6$ | $10$ | $16$ | $22$ | $30$ | $44$ | $68$ | $96$ | $144$ | $182$ | $212$ |
| $c(R_n)$ | $2$ | $4$ | $7$ | $11$ | $19$ | $33$ | $53$ | $83$ | $201$ | $463$ | $1003$ | $2095$ | $4187$ |
| $\operatorname{ord}(R_n)$ | $1$ | $1$ | $2$ | $4$ | $4$ | $4$ | $8$ | $16$ | $64$ | $256$ | $1024$ | $4096$ | $16384$ |

- Exhaustive check over all reduced odd rationals $p/q$ with $1 \le q \le 101$ and $|p| \le 101$ finds **only** $\{0, 1\}$ (hence only $\{0\} \cup \{2^a\}$ up to scaling) as rational fixed points of $R_\infty$.
- `[H]` Whether $\{0\} \cup \{2^a : a \ge 0\}$ exhausts *all* rational fixed points of $R_\infty$ in $\mathbb{Q}_{\mathrm{odd}}$ remains open.

---

## Part III. `[R]` Honest Assessment of Collatz Relevance and Structural Barriers

1. **Why $\mathcal{G}_{\mathrm{Col}}$ cannot directly separate $3x+1$ from cycling rules:** Although $\mathcal{G}_{\mathrm{Col}}$ has rich self-similar group theory (weakly branch, non-solvable, infinite-state, nowhere-dense in $\operatorname{Aut}(\mathcal{T}_2)$ with $\dim_H \le 43/64$, apparent Schreier expansion), its finite pro-$2$ quotients $G_n$ are **literally identical** for $3x+1$, $3x-1$, and $3x+5$ through $n = 8$ because $M_{-1}, M_5 \in G_n(3x+1)$ and $Q^{(3,d)} = Q^{(3,1)} M_d^{-1}$. Thus pro-$2$ invariants of $\overline{\mathcal{G}_{\mathrm{Col}}}$ are structurally sign-blind across $3x+d$.
2. **Why $R_\infty(\mathbb{N}_{\ge 1}) \subseteq \mathbb{N}_{\ge 1}$ is genuinely sign-sensitive yet does not bypass the core barrier:** Unlike $\overline{\mathcal{G}_{\mathrm{Col}}}$, the integrality condition $R_\infty(\mathbb{N}_{\ge 1}) \subseteq \mathbb{N}_{\ge 1}$ sharply distinguishes $3x+1$ from $3x-1$, $3x+5$, and $5x+1$, and cleanly links $2$-adic isometry geometry to exact stopping times ($\lceil \log_2 R_\infty(n) \rceil = \tau_1^T(n)$) and inverse-tree fractal dimension ($\log_2(4/3)$). However, every finite $2$-adic truncation $R_n: \mathbb{Z}/2^n\mathbb{Z} \to \mathbb{Z}/2^n\mathbb{Z}$ is a bijection and cannot distinguish an integer output from a rational or non-rational $2$-adic limit; equivalently, showing $R_\infty^{-1}$ maps the dimension-$\log_2(4/3)$ arithmetic set $\{M : 3^{\operatorname{wt}(u)} \mid (2^m - B(u))\}$ *surjectively* onto $\mathbb{N}_{\ge 1}$ is precisely the global archimedean backward-tree coverage problem of the Collatz conjecture.
