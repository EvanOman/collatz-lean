# Wave 81 Synthesis & Autopsy — Continent 44 (`Theorem H`: Exact `2^a`-Periodic Haar/Entropy/Trap Classification, `T_crit`, & `W8`) & Continent 45 (Dynamical Zeta / Polynomial Method / `MSO` Kills) (`Test 75`)

> **Epistemic Status:** **Continent 44 (`Theorem H`, Stage-1 Permanent-Theory Classification of all `2^a`-periodic `3n + r_i` maps) proved and verified exhaustively across all `256` `a = 3` and `16,777,216` `a = 4` residue tables** (blind to `3n - 1`, queued for Wave 82 Stage-2 hostile refereeing + dossier promotion); **two sharp adversarial controls banked** (`T_crit` at `M = 8` with a verified length-`44,333` positive cycle, and `W8` at `M = 16`, trap-free with positive stationary drift `p_odd = 98/113`); and **Continent 45A (Dynamical Zeta / Dwork / Lefschetz) & 45B (Chevalley–Warning / Alon Nullstellensatz / Treewidth / `MSO`) `KILLED`** (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 75** in [`docs/STATUS.md`](../../docs/STATUS.md).

---

## 1. Mission 1 — Continent 44: `Theorem H` (Stage-1 Classification of `2^a`-Periodic Maps)

Let `N = 2^{a-1}`, `τ(i) = (3i + r_i)/2 mod N` for odd `i mod 2^a`, and let `A_r` be the `2`-out-regular transfer multigraph on `ℤ/N` (`e → e/2, e/2 + N/2` for even `e`; `e → τ(e), τ(e + N)` for odd `e`).

- **`Lemma 0` (Exact Markov Property, `[P]`):** On Haar-random `x ∈ ℤ_2`, `(T_r^k x mod N)` is exact Markov chain `P = A_r/2`, and the parity subshift is the sofic shift presented by `A_r`.
- **`Theorem H` (Stage-1, `[P][C]`):**
  1. **Haar Criterion:** `T_r` preserves `ℤ_2`-Haar measure **iff** `τ` is a bijection onto `ℤ/N` (`N!` of `N^N` tables: `24` at `a = 3`, `40,320` at `a = 4`; first non-constant Haar tables appear at `a = 3`).
  2. **Haar ⇒ Bernoulli ⇒ No Trap + Descent:** Bijective `τ` forces every length-`n` parity cylinder to have measure `2^{-n}`, forbidding every proper clopen forward-invariant subset at ANY modulus `2^b` and yielding Terras density-1 descent (`log_2(3/4)` per odd step).
  3. **Exact Level-`a` Trap Detection:** `T_r` has no congruence trap at ANY `2^b` **iff** `A_r` is strongly connected **iff** `0` is recurrent.
  4. **Entropy Equivalence:** Parity subshift is full **iff** `h = 1` **iff** `ℤ_2`-Haar-preserving (diamond argument via Lind–Marcus Thm 8.1.16; `0 / 16,777,216` non-Haar tables are full-shift).
  5. **Exact `2`-Adic Dynamical Zeta Function:** `#Fix_{ℤ_2}(T_r^n) = Tr(A_r^n)`, so `ζ_{T_r}(z) = 1 / det(I - z A_r)`. At `a = 3`, the `24` Haar tables split into three zeta classes of `8` (`1/(1 - 2z)`, `1/((1 - 2z)(1 - z))`, `1/((1 - 2z)(1 + z))`), proving level-wise parity bijection (`8/24`, `1`-Lipschitz `r`) is strictly stronger than Haar preservation (`24/24`).

### Exhaustive Regime Census (`[C]`, `a = 3` exact `Fraction`, `a = 4` checked on closest margin `p_odd = 53/84`)

| Regime | `a = 3` (`256`) | `a = 4` (`16,777,216`) | Witness |
|---|---|---|---|
| Haar (`h = 1`, no trap, drift `< 0`) | `24` | `40,320` | `r = (1, 5, 3, 3)` |
| `h < 1`, no trap, drift `< 0` | `137` | `9,558,529` | `r = (5, 7, 1, 3)` (`p_odd = 1/4`) |
| `h < 1`, no trap, drift `> 0` | `0` | `443,936` | **`W8`** (`p_odd = 98/113`) |
| `h < 1`, trap, all closed classes drift `< 0` | `11` | `2,625,963` | `r = (1, 1, 5, 5)` (`p_odd = 3/5`) |
| `h < 1`, trap, mixed | `0` | `4,224` | `r mod 16 = (1,13,3,11,9,5,11,3)` |
| `h < 1`, trap, all closed classes drift `> 0` | `84` | `4,104,244` | `T_8`, `r = (1, 5, 1, 1)` (`h = log_2 φ`) |

- **Converse refuted in every direction (`[P][C]`):** `h < 1` does NOT force a trap or divergence (`137/256`, `9.56M/16.8M`), `16` non-Haar irreducible tables at `a = 3` share Collatz's exact `p_odd = 1/2`, traps do NOT force divergence (`11` negative-drift traps), and no-trap does NOT force descent from `M = 16` (`443,936` irreducible positive-drift tables).
- **Two New Adversarial Controls Banked (`[C]`):**
  - **`T_crit` (`M = 8`, `r = (7, 9, 7, 11)`):** Trap-free, negative drift (`p_odd = 5/8`, drift `-0.0094/step`), hosting a verified positive cycle of length **`44,333`** (`27,971` odd steps, `11`-bit minimum, `466`-bit peak, reached from `n = 1603`).
  - **`W8` (`M = 16`, `r mod 16 = (3, 13, 3, 11, 1, 9, 15, 9)`):** Trap-free (`0` recurrent), **positive stationary drift `p_odd = 98/113`**, `h ≈ 0.694`; all starts `1..400` exceed `2^{3000}` with no cycle found (smallest trap-free instance of the Matthews–Leigh divergence conjecture — immune to every congruence argument by Part 3).
- **`T_12` & `RCWA(ℤ)` Invariants (`[P][C]`):** `3ℤ` is invariant iff `3 ∣ r_i` for odd `i ≡ 0 mod 3`, reducing `T_12` on `3ℤ` to `a = 2, r' = (3, 1)` (`τ ≡ 1` trap); Kohl's `RCWA(ℤ)` invariants (`Mod`, multiplier, divisor, wild, non-balanced) are identical across all `T_r` at fixed `a` (`F1` blind to `3n - 1`).

---

## 2. Mission 2 — Continent 45 (Zeta/Trace, Polynomial Method, Treewidth/`MSO`): **`KILLED`**

1. **45A — Dynamical Zeta & Dwork/Lefschetz Trace (`[P][C]`):** `ι(x) = -x` is an isometric analytic conjugacy `(ℤ_2, T_+) ≅ (ℤ_2, T_-)` so every functorial `2`-adic trace gives `Tr = 2^n` identically; `1_ℕ` is neither continuous nor trace-class on `ℤ_2`; no adelic lift exists (parity undefined on `ℤ_p`, `p` odd); `1/(1 - 2z) = ∏_{d odd} ζ_d(z)` pools all odd `d`; and on `ℓ²(ℕ)`, `ζ_ℕ = 1/((1 - z)(1 - z^2))` is circular (`F6`).
2. **45B.1 — Polynomial Method over `𝔽_p` (`[P][C]`):** On `{0, 1}^S`, `Q(w) = ∑_j 2^j w_j ∏_{i > j} (1 + 2 w_i)` has unique multilinear top coefficient `2^{S-1} ≢ 0`, so **`deg Q = S`** — saturating Chevalley–Warning / Ax–Katz (plus wrong sign) and rendering Combinatorial Nullstellensatz (`2^{S - deg} = 1`) vacuous. Indicator `1 - Q^{p-1}` has degree `(p - 1) min(K, S - K) ≫ S`; small primes equidistribute (`zeros · p / C(S, K) ∈ [0.97, 1.06]` across `(30, 18), (27, 17), (20, 12)`), and `3n - 1` has identical degrees.
3. **45B.2 — Treewidth / Minors / `MSO` (`[P]`):** Every functional graph `(ℕ, f)` is a pseudoforest (treewidth `≤ 2`, no `K_4` minor, bounded cliquewidth) identically across `3n ± 1`; isomorphism invariants ARE the cycle-length multiset and acyclic component count (`F6`), and `"every T-closed set containing x contains 1"` is an `MSO` sentence restating `Collatz.Conjecture`.
