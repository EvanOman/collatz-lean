# Research Methodology: Vertical Positive-Engine Waves & Selective Formalization

> **Core Objective:** Solve `Collatz.Conjecture` (or a complete unconditional half: `No Nontrivial Cycles`, `Finiteness of Nontrivial Cycles`, or `No Divergent Orbits`) in [`Collatz/Statement.lean`](../Collatz/Statement.lean). Maximize verified progress toward a real global proof per unit of human and compute attention.

---

## 1. Guiding Principles

### 1.1 Wave-Based Search With Ideas in Tension
Research proceeds in structured **waves**. Within each wave, concurrent tracks explore **genuinely competing hypotheses in tension** designed to **maximize entropy reduction** — partitioning the remaining search and solution space rather than duplicating variations of one angle.

- **One wave at a time:** Finish, evaluate, and reconcile Wave `N` before launching Wave `N + 1`.
- **Vertical lifting over horizontal hopping:** Maintain **at most 1–2 active Positive Engine Candidates** at any time. Once a positive candidate survives initial control falsification, push it **vertically** for 3–5 consecutive passes (abstracting its core mechanism, strengthening its interface, or replacing its weakest bridge) rather than abandoning it for a brand-new unrelated theme every wave.

### 1.2 Hard Ban on Incrementalism
The repository already contains **7,350+ kernel-verified theorems**, a **31-Test Elimination Filter** ([`docs/STATUS.md`](STATUS.md)), and a **15-Way Rosetta Stone**. Further incremental constant-shaving will not solve Collatz.

**Strictly forbidden as wave objectives:**
- Finite-circuit ceiling bumps (`m ≤ M` circuit extensions).
- Growth/span exponent tweaks (`K^{1+ε}` bumps) or survivor-count shaves (`N_0 < K^{2-ε}`).
- Krasikov–Lagarias `α*(k)` LP bumps or density-`1` stopping-time refinements.
- Adding a 16th `⟺` Rosetta Stone equivalence that preserves 100% of Collatz's rigidity on both sides.

**Required instead — Asymmetric Probe-Obstruction Interfaces:**
Frame candidate mechanisms asymmetrically as two cleanly separated halves:
1. **Domain-Specific Encoder:** *"If a Collatz counterexample (cycle or divergent orbit) exists, it produces a concrete structured probe / tensor / invariant object `P` satisfying explicit constraints."*
2. **Domain-Blind Impossibility Engine:** *"No object `P` satisfying those constraints can exist"* — an independent theorem in algebra, analysis, or arithmetic geometry that forgets Collatz.

### 1.3 Fast-Kill Negative Barriers — Zero Lean on Dead Ends
- **Do NOT formalize negative barriers, impossibility countermodels, or redundant equivalences in Lean.**
- When an idea fails or a barrier is suspected, settle it in **< 30 minutes** with an exact-arithmetic Python/C++ falsification script plus a concise 1-page markdown autopsy (`research/autopsies/` or `research/wave<N>/`).
- Record killed mechanisms in [`docs/STATUS.md`](STATUS.md) (Elimination Filter) so future waves never rediscover them, without burning thousands of lines of Lean on dead ends.

---

## 2. The 4-Stage Wave Lifecycle

Every positive engine candidate moves through four gated stages. No candidate skips a gate.

### Stage 0 — Gate-0 Scaling Spec & 5-Control Kill Switch (Math + Python, 0 Lines of Lean)
Before writing any heavy proof or Lean code, produce:
1. **A 1-page Engine Spec (`research/engines/<name>.md`):**
   - Exact asymmetric interface (`Counterexample ⇒ Probe P` and `No such P exists`).
   - An explicit **winning scaling margin** (upper bound from the counterexample strictly beaten by a diverging lower bound from the impossibility engine).
   - A numbered **Load-Bearing Gap Ledger** listing the 1–3 unproved lemmas standing between the engine and `Collatz.Statement`.
2. **An Executable Control-Group Gauntlet (`scripts/gauntlet_<name>.py`, exit code `0`):**
   Test the candidate mechanism numerically and structurally against **all five mandatory controls** (plus the 31-Test Elimination Filter in [`docs/STATUS.md`](STATUS.md)):
   - **`3n - 1`** (positive cycles `5`, `17`; sign-conjugate to `3n + 1` in `ℤ_2`),
   - **`3n + 5`** (positive cycle `187`, `gcd(D, Q) = D/5`),
   - **`5n + 1`** (cycles `13`, `17` and diverging orbits mirroring Benford/Sturmian laws),
   - **Carry-free `𝔽_2[t]`** (`3n + b` cycles for `b = 13, 31, 35`, exact parity bijection without integer carries),
   - **Bounded-offset perturbations `U_*(x) = (3x + d(x)) / 2^{a(x)}`** (`1 ≤ d(x) ≤ 47`, `d(x) ≡ 1 mod 6`, Tests 28 & 28b preserving canonical transfer, positive real attenuation, spatial Tao `3^n`-laws, and `(1/2) log(4/3)` conservation).

**Kill rule:** If you cannot pinpoint the **exact line** in the 1-page scaling argument that *breaks* on every single control (using both integer carries and the exact global constant `d = +1`), mutate or discard the engine immediately.

### Stage 1 — Vertical Engine Sprint (Pure Math / Exact Computation, 0 Lines of Lean)
For the 1–2 active engines that pass Gate-0:
- Run deep, uninterrupted vertical passes attacking **Gap #1** (the highest-risk load-bearing gap) or lifting the engine's core abstraction to eliminate fragile assumptions.
- Pair every claimed analytic/algebraic inequality with exact-arithmetic Python checks across small-to-medium parameters and control maps.

### Stage 2 — Adversarial Math Referee Pass (Pre-Lean Audit)
Before opening Lean on any candidate proof sketch, run an explicit adversarial referee audit checking four recurring failure modes:
1. **Sign, Orientation & Parity Audit:** Re-derive every sign, floor/ceiling, and cancellation direction from scratch on concrete numerical witnesses.
2. **Boundary & Degeneracy Check:** Stress-test extreme words (all-`1` runs, huge `v_2` jumps, continued-fraction convergents of `log₂ 3`, critical shells `d(x) ≍ 1/L`).
3. **Hypothesis & Dependency Minimization:** Verify every external theorem's exact hypotheses are met and prune unused dependencies.
4. **Bridge-Replacement Check:** Identify the single ugliest/most fragile step and test whether a cleaner structural mechanism replaces it.

### Stage 3 — Selective Lean Formalization (`Comparator` Bridge + `*Support` Bottlenecks Only)
Lean is our **anti-hallucination lock** — it stays mandatory for every surviving positive engine, but is **ruthlessly scoped** (typically `200–1,000` lines per module, never `12,000`-line monoliths for exploratory detours):
1. **Bridge Theorem First:** Formalize the conditional reduction *"If Gap #1 ∧ … ∧ Gap #k hold, then `NoNontrivialCycles` / `NoDivergentOrbits` / `Collatz.Conjecture` holds"* directly targeting frozen [`Collatz/Statement.lean`](../Collatz/Statement.lean). This kernel-proves the engine is non-vacuous and actually closes the target.
2. **Riskiest `*Support` Gap Next:** Formalize **Gap #1** (the single highest-risk load-bearing lemma) in an isolated Lean module with targeted imports (never `import Mathlib`), zero `sorry`/`admit`/`native_decide`/custom axioms, and `#print axioms` checked strictly within `[propext, Classical.choice, Quot.sound]`.
3. **Fast-Fail Bounce:** If Lean exposes a hidden sign error or missing hypothesis in Gap #1, stop formalizing immediately and bounce back to Stage 1/2 before touching Gaps #2–#k.
4. **Shortcut Rule:** When a complete proof is in hand, formalize the **shortest direct proof** to [`Collatz/Statement.lean`](../Collatz/Statement.lean), leaving optional generalizations and companion inequalities explicitly out of scope.

---

## 3. Concrete Wave Deliverables & Scoreboard

Every wave must produce tangible, verifiable artifacts — even when a wave is purely in Stage 0–2:

| Wave Stage | Required Deliverables | Primary Success Metric |
|---|---|---|
| **Stage 0–1 (Discovery / Sprint)** | 1. Updated Engine Spec + Gap Ledger (`research/engines/<name>.md`)<br>2. Executable 5-Control Gauntlet (`scripts/gauntlet_<name>.py`, exit `0`)<br>3. Any killed dead ends logged concisely in [`docs/STATUS.md`](STATUS.md) | Surviving 5-control gauntlet with explicit winning margin, **or** fast kill (<30 min, 0 LOC Lean) |
| **Stage 2 (Adversarial Referee)** | Written referee audit with ranked Load-Bearing Gap Ledger & concrete numerical counter-checks | Every sign, boundary, and hypothesis verified before Lean investment |
| **Stage 3 (Selective Lean)** | Isolated `*Support` or Bridge Lean module (`Collatz/Wave<N>/...`), `lake build` exit `0`, `ci_audit.py` clean | **Load-bearing gaps closed toward frozen `Collatz/Statement.lean`** (not raw theorem count) |

---

## 4. Trust, Hygiene & Resource Discipline

- **Frozen Target:** Never modify [`Collatz/Statement.lean`](../Collatz/Statement.lean) (SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`).
- **Standard Axioms Only:** Every Lean theorem must pass `scripts/ci_audit.py --check-links --check-axioms` with zero `sorry`, zero `admit`, zero `native_decide`, zero custom `axiom`, and `#print axioms ⊆ [propext, Classical.choice, Quot.sound]`.
- **Epistemic Honesty:** Clearly tag every claim as `LEAN_CHECKED`, `COMPUTATIONAL_EVIDENCE`, `CONJECTURAL / OPEN_GAP`, or `KILLED`. Never claim proof or disproof beyond what the Lean kernel verifies.
- **Public Hygiene:** Keep all committed code, scripts, and markdown free of local paths, personal emails, or private tooling identifiers.
