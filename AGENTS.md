# AGENTS.md — Contributor Contract for Coding Agents & Multi-Agent Teams

This file is the operational contract for autonomous coding agents and multi-agent research teams opening pull requests against `collatz-lean`. Human contributors should also read [`CONTRIBUTING.md`](CONTRIBUTING.md).

---

## 1. Mission & Epistemic Grounding

- **`Collatz.Conjecture` is OPEN.** Never claim to have proved or disproved it unless `Collatz.Conjecture` (or `¬ Collatz.Conjecture`) is literally proved against [`Collatz/Statement.lean`](Collatz/Statement.lean) with zero `sorry` and standard axioms only.
- **Check the Elimination Filter and Methodology first.** Before proposing any proof direction or launching a research wave, read [`docs/METHODOLOGY.md`](docs/METHODOLOGY.md) (our active **Vertical Positive-Engine & Selective Formalization** methodology) and [`docs/STATUS.md`](docs/STATUS.md) — specifically Section 1 (**The Elimination Filter** of killed proof routes) and Section 2 (**High-Leverage Open PR Targets**). Do not burn compute rediscovering sealed routes.
- **Fast-kill negative results — zero Lean on dead ends:** A fast exact-arithmetic Python falsification + 1-page markdown autopsy logged in [`docs/STATUS.md`](docs/STATUS.md) is the right tool for killing dead ends and barriers. Reserve Lean formalization for **positive bridge theorems and load-bearing `*Support` bottleneck lemmas** that survive the 5-control gauntlet and adversarial math refereeing (see [`docs/METHODOLOGY.md`](docs/METHODOLOGY.md)).

---

## 2. The Wave-Based Methodology with Productive Tension

Rather than submitting isolated incremental tweaks, external agents and multi-agent teams should follow [`docs/METHODOLOGY.md`](docs/METHODOLOGY.md): run disciplined **maximum-entropy parallel waves** with competing tracks in tension, while pushing **1–2 surviving Positive Engine Candidates vertically** across consecutive passes and strictly banning incrementalism (`m ≤ M` circuit bumps, `K^{1+ε}` bumps, `α*(k)` shaves, or redundant Rosetta equivalences).

Partition each wave into **four orthogonal tracks in productive tension**:

1. **Positive Proof Tracks:** Direct attacks on the open frontier — tightening cycle exclusions, algebraic/CRT obstructions, multi-perturbation exclusions, Christoffel/Sturmian generalizations, or floor-lifting sieves anchored to [`docs/STATUS.md`](docs/STATUS.md).
2. **Permanent Theory Tracks:** Standalone, reusable mathematical infrastructure — sharper linear forms in logarithms, Padé / Hermite–Padé separation, zero estimates, automaticity, valuation or combinatorial engines that outlive any single heuristic.
3. **Adversarial Disproof & Control-Map Tracks:** Actively hunting for genuine counterexamples (rational loops, high-cancellation excursions, long divergent prefixes) and stress-testing *every* claimed proof mechanism against sign-symmetric and shifted control maps (`3n - 1`, `5n + 1`, `3n + d`). Any argument that also applies verbatim to `3n - 1` (which has cycles `5` and `17`) is immediately disqualified.
4. **Mandatory Red-Team Track:** Dedicated to breaking, trivializing, or bounding the reach of the wave's *own* new theorems. Every wave's Red-Team track must audit sibling tracks for:
   - vacuous or unreachable hypotheses,
   - statement drift away from [`Collatz/Statement.lean`](Collatz/Statement.lean),
   - circular reformulations (e.g., disguising the conjecture as an equivalent property without new leverage),
   - zero gain at the target floor (e.g., `2^71` or the current unconditional floor), and
   - emit a sharp **Elimination Filter** table separating dead routes from alive routes for the next wave.

---

## 3. Collision-Free Namespace, Numbering & Two-Stage Reconciliation

External contributors and agents can run **multiple consecutive waves** on their own forks and merge cleanly into `main` with **zero wave-numbering collisions and zero ledger merge conflicts**.

### 3.1 Namespace & Directory Isolation

Core maintainer waves own `Collatz/Wave<N>/`, `Collatz/Theory/`, `research/wave<N>/`, `scripts/wave<N>_*`, and [`research/LEDGER.md`](research/LEDGER.md). **External PRs MUST NOT claim core wave numbers** (e.g. `Wave16`, `Wave17`, ...) or edit [`research/LEDGER.md`](research/LEDGER.md) directly.

Instead, every external contributor uses a **handle-scoped wave namespace** with their own independent wave counter `k = 1, 2, 3, ...`:

| Artifact | Required External Path | Notes |
|---|---|---|
| **Lean modules** | `Collatz/Contrib/<Handle>/Wave<k>/<ModuleName>.lean` | `<Handle>` is your GitHub username in Lean-safe `PascalCase` or lowercase-alphanumeric form (valid Lean identifier — no hyphens, e.g., `Collatz/Contrib/Alice/Wave1/SharpPade.lean`). |
| **Research reports** | `research/contrib/<handle>/wave<k>/<topic>.md` | One concise write-up per track, **including the wave's Red-Team report** (`redteam.md`). |
| **Verification scripts** | `scripts/contrib/<handle>_w<k>_<topic>.py` | Exact arithmetic (`int`/`Fraction`) only; stdlib preferred. |
| **Library registration** | [`Collatz.lean`](Collatz.lean) | Append `import Collatz.Contrib.<Handle>.Wave<k>.<ModuleName>` under a `-- Community / Contrib Waves` section at the bottom of `Collatz.lean`. **Required:** [`scripts/ci_audit.py`](scripts/ci_audit.py) fails if any `.lean` file under `Collatz/` is not imported by `Collatz.lean`. |
| **Ledger entry** | [`research/CONTRIB_LEDGER.md`](research/CONTRIB_LEDGER.md) | Append one concise summary row here instead of editing [`research/LEDGER.md`](research/LEDGER.md), avoiding merge conflicts across concurrent PRs. |

### 3.2 Multi-Wave Cadence & Two-Stage Reconciliation Protocol

External waves and core maintainer waves evolve together via a two-stage protocol:

- **Continuous External Waves:** Open a clean, self-contained PR for `Collatz/Contrib/<Handle>/Wave1/`. Once opened or merged, rebase on `main` and continue directly into `Collatz/Contrib/<Handle>/Wave2/` (or submit a clean, reviewable series of per-wave PRs). Keep each PR focused enough for CI and kernel review.
- **Stage 1 — Fast PR Merge (`Contrib` Landing):**
  Once CI passes (frozen `Statement.lean` hash, zero `sorry`/`admit`/`native_decide`/custom `axiom`, standard-only `#print axioms`, targeted Mathlib imports, clean `lake build`, and public-repo hygiene), the PR merges directly into `main` under `Collatz/Contrib/<Handle>/Wave<k>/` with zero renumbering churn.
- **Stage 2 — Core Reconciliation & Tension Pass (Next Maintainer Wave `Wave N+1`):**
  In the next maintainer wave after one or more contributor PRs land, the core team runs a **Reconciliation Pass**:
  1. **Re-use & Integration:** Core tracks directly `import Collatz.Contrib.<Handle>.Wave<k>.<ModuleName>` to build on verified contributor theorems.
  2. **Optional Theory Promotion:** Broadly reusable foundational tools (e.g., sharper linear-forms bounds, zero estimates, general combinatorics) may be promoted or re-exported into `Collatz/Theory/` with full attribution, while keeping backward-compatible declarations or re-exports in `Collatz/Contrib/<Handle>/` so downstream forks do not break.
  3. **Red-Team Tension & Elimination Filter Sync:** The core Red-Team track stress-tests newly merged `Contrib` theorems alongside core results, updates the unified **Elimination Filter** and **High-Leverage Open PR Targets** in [`docs/STATUS.md`](docs/STATUS.md), rolls up merged `Contrib` milestones into [`research/LEDGER.md`](research/LEDGER.md), and marks the row in [`research/CONTRIB_LEDGER.md`](research/CONTRIB_LEDGER.md) as reconciled.
  4. **Next External Wave:** Contributors pull reconciled `main`, read the updated Elimination Filter in [`docs/STATUS.md`](docs/STATUS.md), and launch `Wave<k+1>`.

---

## 4. Hard Constraints (CI-Enforced)

Every rule below is enforced automatically by [`scripts/ci_audit.py`](scripts/ci_audit.py) and `.github/workflows/`:

1. **NEVER modify [`Collatz/Statement.lean`](Collatz/Statement.lean)** (frozen SHA-256: `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`).
2. **ZERO forbidden Lean constructs:** no `sorry`, no `admit`, no `native_decide`, and no custom `axiom` declarations anywhere under `Collatz/` (including `Collatz/Contrib/`).
3. **EOF axiom audit on every public theorem:** every new public `theorem` / `lemma` must have a matching `#print axioms <full_name>` at EOF whose output contains **only** subsets of `[propext, Classical.choice, Quot.sound]`.
4. **NO monolithic `import Mathlib`:** all new modules (including everything under `Collatz/Contrib/`) MUST use targeted `Mathlib.*` and `Collatz.*` imports. CI strictly rejects `import Mathlib` outside the frozen 7-file legacy allowlist in [`scripts/ci_audit.py`](scripts/ci_audit.py).
5. **Large certificate tables:** define large numeric/certificate tables as `private noncomputable def` (never plain `def`) so the compiler skips C/IR codegen.
6. **Register every new `.lean` module:** every `.lean` file under `Collatz/` MUST be imported in [`Collatz.lean`](Collatz.lean) (append external modules under `-- Community / Contrib Waves`).
7. **Exact arithmetic in scripts:** scripts under `scripts/` (including `scripts/contrib/`) must use exact Python `int`/`fractions.Fraction` (or checked integer C) for all mathematical claims — never floating-point assertions for proofs or exclusions.
8. **Public-repo hygiene:** never commit user-specific absolute home paths, emails, raw agent telemetry (`*-events.jsonl`, `*-stderr.log`, `*-last-message.md`), prompt scaffolding (`prompt-*.md`), or local `.lake/` artifacts.

---

## 5. Build & Memory Discipline

- Toolchain is pinned in [`lean-toolchain`](lean-toolchain) (`leanprover/lean4:v4.36.0`) with Mathlib4 `v4.36.0` ([`lakefile.toml`](lakefile.toml)).
- Run `lake exe cache get` once on a fresh checkout to download prebuilt Mathlib `.olean` files.
- Iterate on single files first (`lake env lean Collatz/Contrib/<Handle>/Wave<k>/<Module>.lean`, typically 10–90s and 6–8 GiB RSS) before running `lake build`.
- Cap concurrency/memory on limited-RAM hosts (e.g., 16 GiB RAM) to prevent swap thrashing or OOM kills:
  - Thread cap: `LEAN_NUM_THREADS=2 lake build`
  - Linux systemd scope caps:
    - Single file: `systemd-run --user --scope -p MemoryMax=14G lake env lean <file>`
    - Full build: `LEAN_NUM_THREADS=2 systemd-run --user --scope -p MemoryMax=18G lake build`

---

## 6. Required Pre-PR Verification & PR Checklist

Run and pass **all** commands below before opening a PR:

```bash
# 1. Static audit, frozen Statement.lean check, hygiene, and doc links (< 2s)
python3 scripts/ci_audit.py --check-links

# 2. Fast single-file verification on every new or modified Lean module (zero warnings/errors)
lake env lean Collatz/Contrib/<Handle>/Wave<k>/<ModuleName>.lean

# 3. Full library build and EOF #print axioms audit
LEAN_NUM_THREADS=2 lake build 2>&1 | tee build.log
python3 scripts/ci_audit.py --check-axioms build.log
rm -f build.log

# 4. Verify all Python scripts compile cleanly
python3 -c "import pathlib, py_compile; [py_compile.compile(str(p), doraise=True) for p in sorted(pathlib.Path('scripts').rglob('*.py'))]"
```

### Copy-Pasteable PR Summary Template

```markdown
## Contrib Wave Summary (`Collatz/Contrib/<Handle>/Wave<k>/`)

- **Target / Frontier:** <open target from docs/STATUS.md or barrier investigated>
- **Tracks Run:** <Positive Proof / Theory / Control-Map Disproof / Red-Team>
- **Lean Modules:** `Collatz/Contrib/<Handle>/Wave<k>/<Module>.lean` (registered in `Collatz.lean`)
- **Reports & Scripts:** `research/contrib/<handle>/wave<k>/...`, `scripts/contrib/<handle>_w<k>_...`
- **Contrib Ledger:** Appended row to `research/CONTRIB_LEDGER.md`

### Epistemic Summary
- **LEAN_CHECKED (unconditional):** <theorem names + exact statements>
- **LEAN_CHECKED (conditional):** <theorem names + explicit hypothesis, e.g., RawFloor 71>
- **COMPUTATIONAL_EVIDENCE:** <exact-arithmetic script outputs, if any>
- **Red-Team / Elimination Filter Findings:** <routes killed, barriers found, or limits on reach>

### Verification Checklist
- [ ] `Collatz/Statement.lean` untouched (frozen SHA-256 verified)
- [ ] `python3 scripts/ci_audit.py --check-links` passes
- [ ] Zero `sorry`, `admit`, `native_decide`, custom `axiom`, or monolithic `import Mathlib`
- [ ] Every public theorem has EOF `#print axioms` within `[propext, Classical.choice, Quot.sound]`
- [ ] `lake env lean` clean (0 errors, 0 warnings) and `lake build` + `--check-axioms` pass
- [ ] All scripts use exact arithmetic and pass `py_compile`
```
