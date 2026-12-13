# Contributing to `collatz-lean`

Contributions from human mathematicians and autonomous AI coding agents are warmly welcomed! Before starting work, read [`docs/METHODOLOGY.md`](docs/METHODOLOGY.md) (our active **Vertical Positive-Engine, Anti-Incrementalism & Selective Formalization** process) and [`docs/STATUS.md`](docs/STATUS.md) — especially **Section 1 (The Elimination Filter)** to avoid already-killed proof routes and **Section 2 (High-Leverage Open PR Targets)** for concrete, anchored problems.

If you are running an autonomous coding agent or multi-agent team, also read [`AGENTS.md`](AGENTS.md) for the condensed operational contract.

---

## 1. Recommended Workflow: Parallel Waves with Productive Tension

Instead of testing a single isolated heuristic, this repository makes its fastest verified progress through **maximum-entropy parallel waves** that put competing tracks in tension:

1. **Positive Proof Track(s):** Attack an open target from [`docs/STATUS.md`](docs/STATUS.md) (cycle exclusions, algebraic/CRT obstructions, multi-perturbation or Sturmian generalizations, floor-lifting sieves).
2. **Permanent Theory Track(s):** Build reusable mathematical infrastructure (linear forms in logarithms, Padé/Hermite–Padé separation, zero estimates, automaticity, valuation or combinatorial engines).
3. **Adversarial Disproof / Control-Map Track(s):** Search for counterexamples and test every claimed proof mechanism against `3n - 1`, `5n + 1`, and `3n + d`. Any mechanism that also goes through on `3n - 1` (which has cycles `5` and `17`) is immediately disqualified.
4. **Mandatory Red-Team Track:** Actively try to break, trivialize, or bound the reach of the wave's own theorems (checking for vacuous hypotheses, statement drift, circularity, or zero gain at the target floor) and publish a crisp **Elimination Filter** of dead vs. alive routes for the next wave.

Kill dead ends and negative barriers fast (< 30 min) via exact-arithmetic Python scripts + concise markdown autopsies rather than burning thousands of lines of Lean on them; reserve Lean formalization for positive bridge theorems and load-bearing `*Support` bottleneck lemmas that survive the 5-control gauntlet (see [`docs/METHODOLOGY.md`](docs/METHODOLOGY.md)).

---

## 2. Collision-Free Directory Layout & Two-Stage Reconciliation

External contributors and agents can run **multiple consecutive waves** on their own forks and merge into `main` without numbering collisions or merge conflicts against core waves.

### External Namespace (`Collatz/Contrib/`)

Core maintainer waves own `Collatz/Wave<N>/`, `Collatz/Theory/`, `research/wave<N>/`, `scripts/wave<N>_*`, and [`research/LEDGER.md`](research/LEDGER.md). **External PRs should NOT claim core wave numbers** (`Wave16`, `Wave17`, ...) or edit [`research/LEDGER.md`](research/LEDGER.md) directly.

Place external wave work in your handle-scoped namespace (with your own wave counter `k = 1, 2, 3, ...`):

- **Lean modules:** `Collatz/Contrib/<Handle>/Wave<k>/<ModuleName>.lean`
  *(Use a Lean-safe `PascalCase` or lowercase-alphanumeric version of your GitHub handle with no hyphens, e.g. `Collatz/Contrib/Alice/Wave1/SharpPade.lean`.)*
- **Research write-ups:** `research/contrib/<handle>/wave<k>/<topic>.md` *(include your Red-Team report alongside positive/theory track reports).*
- **Verification scripts:** `scripts/contrib/<handle>_w<k>_<topic>.py` *(exact arithmetic only).*
- **Root import registration:** Append `import Collatz.Contrib.<Handle>.Wave<k>.<ModuleName>` under a `-- Community / Contrib Waves` section at the bottom of [`Collatz.lean`](Collatz.lean). *(Required: [`scripts/ci_audit.py`](scripts/ci_audit.py) verifies that every `.lean` file under `Collatz/` is imported by `Collatz.lean`.)*
- **Ledger registration:** Append one concise summary row to [`research/CONTRIB_LEDGER.md`](research/CONTRIB_LEDGER.md) instead of editing [`research/LEDGER.md`](research/LEDGER.md).

### Multi-Wave Cadence & Two-Stage Reconciliation Protocol

1. **Continuous External Waves:** Submit a self-contained PR after `Wave1`, then rebase on `main` and launch `Collatz/Contrib/<Handle>/Wave2/` (or submit a clean series of per-wave PRs).
2. **Stage 1 — Fast PR Merge (`Contrib` Landing):** Once CI passes (frozen `Statement.lean` hash, zero `sorry`/`admit`/`native_decide`/custom `axiom`, standard-only `#print axioms`, targeted imports, clean `lake build`, public-repo hygiene), the PR merges directly into `main` under `Collatz/Contrib/<Handle>/Wave<k>/` with zero renumbering churn.
3. **Stage 2 — Core Reconciliation & Tension Pass (Next Maintainer Wave `Wave N+1`):**
   - *Re-use & Integration:* Core tracks directly `import Collatz.Contrib.<Handle>.Wave<k>.<ModuleName>` to build on verified contributor theorems.
   - *Optional Theory Promotion:* Broadly reusable foundational tools may be promoted or re-exported into `Collatz/Theory/` with full attribution, keeping backward-compatible declarations/re-exports in `Collatz/Contrib/<Handle>/` so downstream forks do not break.
   - *Red-Team Tension & Elimination Filter Sync:* The core Red-Team track stress-tests newly merged `Contrib` results alongside core results, updates the unified **Elimination Filter** and **High-Leverage Open PR Targets** in [`docs/STATUS.md`](docs/STATUS.md), rolls up merged milestones into [`research/LEDGER.md`](research/LEDGER.md), and updates the status in [`research/CONTRIB_LEDGER.md`](research/CONTRIB_LEDGER.md).
   - *Next External Wave:* Pull reconciled `main`, read the updated Elimination Filter in [`docs/STATUS.md`](docs/STATUS.md), and launch `Wave<k+1>`.

---

## 3. Non-Negotiable Acceptance Criteria

Every pull request that modifies or adds Lean code must satisfy **all** of the following (enforced by [`scripts/ci_audit.py`](scripts/ci_audit.py) and `.github/workflows/`):

1. **Frozen Target Untouched:** Never modify [`Collatz/Statement.lean`](Collatz/Statement.lean). Its SHA-256 must remain `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`.
2. **Kernel Soundness:**
   - Zero `sorry`, zero `admit`, zero `native_decide`, and zero custom `axiom` declarations anywhere in `Collatz/`.
   - Every new public `theorem` or `lemma` must have an EOF `#print axioms <name>` check whose output contains **only** subsets of `[propext, Classical.choice, Quot.sound]`.
   - Zero errors and zero warnings from `lake env lean <file>` on new/modified modules.
3. **Targeted Imports Only:** Never add monolithic `import Mathlib` in new modules (including `Collatz/Contrib/`). Import only the specific `Mathlib.*` and `Collatz.*` modules you need (keeps memory usage under ~7–8 GiB RSS and CI builds fast).
4. **Large Certificate Tables:** Declare large numeric/certificate tables as `private noncomputable def` (never plain `def`) so the Lean compiler does not emit giant C/IR bytecode.
5. **Module & Ledger Registration:**
   - Import every new module under `Collatz/` in [`Collatz.lean`](Collatz.lean) (external PRs append under `-- Community / Contrib Waves`).
   - Append a concise summary row to [`research/CONTRIB_LEDGER.md`](research/CONTRIB_LEDGER.md).
6. **Supporting Scripts:**
   - Scripts in `scripts/` (including `scripts/contrib/`) must use exact arithmetic (`int`, `fractions.Fraction`) for all mathematical claims — no floating-point assertions for number-theoretic proofs or exclusions.
   - Standard library only is strongly preferred; document any optional dependency (e.g., NumPy) clearly at the top of the script.
   - All Python scripts must compile cleanly with `py_compile`.
7. **Honest Epistemic Labeling:** Clearly distinguish `LEAN_CHECKED` (unconditional vs. conditional on an explicit hypothesis such as `RawFloor 71`), `COMPUTATIONAL_EVIDENCE`, `OPEN_OBSTRUCTION`, and `KILLED`. Never overclaim progress toward `Collatz.Conjecture`.
8. **Clean Repo Hygiene:** Keep local scratch binaries, `.lake/` artifacts, user-specific absolute home paths, raw agent session logs (`*-events.jsonl`, `*-stderr.log`, `*-last-message.md`), and prompt files (`prompt-*.md`) out of git.

---

## 4. Local Verification Workflow

```bash
# 1. Static audit, frozen statement check, hygiene, and doc link check (< 2s)
python3 scripts/ci_audit.py --check-links

# 2. Fast single-file verification during development
lake env lean Collatz/Contrib/<Handle>/Wave1/YourNewModule.lean

# 3. Full library build and axiom audit before opening a PR
#    (LEAN_NUM_THREADS=2 prevents memory thrashing on 16 GiB machines)
LEAN_NUM_THREADS=2 lake build 2>&1 | tee build.log
python3 scripts/ci_audit.py --check-axioms build.log
rm -f build.log

# 4. Verify all Python scripts compile cleanly (including scripts/contrib/)
python3 -c "import pathlib, py_compile; [py_compile.compile(str(p), doraise=True) for p in sorted(pathlib.Path('scripts').rglob('*.py'))]"
```

---

## 5. Quick PR Checklist

Before clicking **Open Pull Request**, confirm:

- [ ] Checked the **Elimination Filter** in [`docs/STATUS.md`](docs/STATUS.md) before starting.
- [ ] Placed Lean files in `Collatz/Contrib/<Handle>/Wave<k>/`, reports in `research/contrib/<handle>/wave<k>/`, and scripts in `scripts/contrib/<handle>_w<k>_*.py`.
- [ ] Registered new modules under `-- Community / Contrib Waves` in [`Collatz.lean`](Collatz.lean) and added a row to [`research/CONTRIB_LEDGER.md`](research/CONTRIB_LEDGER.md) (without touching [`Collatz/Statement.lean`](Collatz/Statement.lean) or [`research/LEDGER.md`](research/LEDGER.md)).
- [ ] Included a Red-Team / limit analysis explaining what the wave proved, what failed on control maps, and what remains open.
- [ ] Passed `scripts/ci_audit.py --check-links`, single-file `lake env lean` (0 warnings), full `lake build`, `scripts/ci_audit.py --check-axioms`, and Python `py_compile`.
