# Contributing to `collatz-lean`

Contributions from human mathematicians and AI coding agents are welcome! Before starting work, please read [`docs/STATUS.md`](docs/STATUS.md) — especially the **Elimination Filter** (to avoid already-killed proof routes) and **High-Leverage Open PR Targets**.

If you are an automated coding agent, also read [`AGENTS.md`](AGENTS.md) for a condensed operational contract.

---

## Non-Negotiable Acceptance Criteria

Every pull request that modifies or adds Lean code must satisfy **all** of the following (enforced by [`scripts/ci_audit.py`](scripts/ci_audit.py) and `.github/workflows/lean-ci.yml`):

1. **Frozen Target Untouched:** Never modify [`Collatz/Statement.lean`](Collatz/Statement.lean). Its SHA-256 must remain `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`.
2. **Kernel Soundness:**
   - Zero `sorry`, zero `admit`, zero `native_decide`, and zero custom `axiom` declarations anywhere in `Collatz/`.
   - Every new public `theorem` or `lemma` must have an EOF `#print axioms <name>` check whose output contains **only** subsets of `[propext, Classical.choice, Quot.sound]`.
   - Zero errors and zero warnings from `lake env lean <file>` on new/modified modules.
3. **Targeted Imports Only:** Never add monolithic `import Mathlib` in new modules. Import only the specific `Mathlib.*` and `Collatz.*` modules you need (keeps memory usage under ~7–8 GiB RSS and CI builds fast).
4. **Large Certificate Tables:** Declare large numeric/certificate tables as `private noncomputable def` (never plain `def`) so the Lean compiler does not emit giant C/IR bytecode.
5. **Module Registration:**
   - Import every new module under `Collatz/` in [`Collatz.lean`](Collatz.lean).
   - Add a concise summary row to [`research/LEDGER.md`](research/LEDGER.md) and update [`docs/STATUS.md`](docs/STATUS.md) if your PR advances a headline milestone or closes an open target.
6. **Supporting Scripts:**
   - Scripts in `scripts/` must use exact arithmetic (`int`, `fractions.Fraction`) for all mathematical claims — no floating-point assertions for number-theoretic proofs or exclusions.
   - Standard library only is strongly preferred; document any optional dependency (e.g., NumPy) clearly at the top of the script.
   - All Python scripts must pass `python3 -m py_compile scripts/*.py`.
7. **Honest Epistemic Labeling:** Clearly state what is `LEAN_CHECKED` (unconditional vs. conditional on an explicit hypothesis such as `RawFloor 71`), what is `COMPUTATIONAL_EVIDENCE`, and what remains open. Never overclaim progress toward `Collatz.Conjecture`.

---

## Local Verification Workflow

```bash
# 1. Static audit, frozen statement check, and doc link check (< 2s)
python3 scripts/ci_audit.py --check-links

# 2. Fast single-file verification during development
lake env lean Collatz/Wave16/YourNewModule.lean

# 3. Full library build and axiom audit before opening a PR
lake build 2>&1 | tee build.log
python3 scripts/ci_audit.py --check-axioms build.log
rm -f build.log

# 4. Verify Python scripts compile cleanly
python3 -m py_compile scripts/*.py
```

---

## Organizing a PR

- **New Lean modules:** Place reusable number-theoretic / analytic / automata infrastructure under `Collatz/Theory/`, and focused Collatz research tracks under the next wave directory (e.g., `Collatz/Wave16/`).
- **Research write-ups:** Add a concise Markdown report under `research/theory/` or `research/wave16/` documenting theorem names, proof structure, exact boundary tables, and limits.
- **Keep raw telemetry out of git:** Do not commit local scratch binaries, `.lake/` artifacts, or raw agent session logs (`.gitignore` already excludes `*-events.jsonl`, `*-stderr.log`, `*-last-message.md`, and `prompt-*.md`).
