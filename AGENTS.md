# AGENTS.md — Contributor Contract for Coding Agents

This file is the operational contract for autonomous coding agents opening pull requests against `collatz-lean`.

## 1. Mission & Epistemic Grounding
- **`Collatz.Conjecture` is OPEN.** Never claim to have proved or disproved it unless `Collatz.Conjecture` (or `¬ Collatz.Conjecture`) is literally proved against [`Collatz/Statement.lean`](Collatz/Statement.lean) with zero `sorry` and standard axioms only.
- Before proposing a proof direction, read [`docs/STATUS.md`](docs/STATUS.md) — specifically the **Elimination Filter** (formally killed proof strategies) and **High-Leverage Open PR Targets**.

## 2. Hard Constraints (CI-Enforced)
1. **NEVER modify [`Collatz/Statement.lean`](Collatz/Statement.lean)** (frozen SHA-256: `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`).
2. **ZERO forbidden Lean constructs:** no `sorry`, no `admit`, no `native_decide`, no custom `axiom` declarations anywhere in `Collatz/`.
3. **EOF axiom audit on every public theorem:** every new public `theorem` / `lemma` must have a matching `#print axioms <full_name>` at EOF showing ONLY subsets of `[propext, Classical.choice, Quot.sound]`.
4. **NO monolithic `import Mathlib`:** new modules MUST use targeted `Mathlib.*` and `Collatz.*` imports (CI rejects `import Mathlib` outside the legacy allowlist in [`scripts/ci_audit.py`](scripts/ci_audit.py)).
5. **Large tables:** define large certificate/lookup tables as `private noncomputable def` so the compiler skips codegen.
6. **Register new modules:** every new `.lean` file under `Collatz/` MUST be imported in [`Collatz.lean`](Collatz.lean).
7. **Exact arithmetic in scripts:** scripts in `scripts/` must use exact Python `int`/`Fraction` (or checked integer C) for mathematical claims — never floating-point assertions for exclusions.
8. **No telemetry or absolute paths:** never commit user-specific absolute paths, agent logs (`*-events.jsonl`, `*-stderr.log`, `*-last-message.md`), or prompt scaffolding (`prompt-*.md`).

## 3. Build & Memory Discipline
- Toolchain is pinned in [`lean-toolchain`](lean-toolchain) (`leanprover/lean4:v4.36.0`) with Mathlib4 `v4.36.0` ([`lakefile.toml`](lakefile.toml)).
- Run `lake exe cache get` once on a fresh checkout to download prebuilt Mathlib oleans.
- Iterate on single files first (`lake env lean Collatz/<Path>.lean`, typically 10–90s and 6–8 GiB RSS) before running `lake build` (~2 min, ~16–18 GiB RSS).
- On Linux hosts, cap memory to prevent OOM kills:
  - Single file: `systemd-run --user --scope -p MemoryMax=14G lake env lean <file>`
  - Full build: `systemd-run --user --scope -p MemoryMax=18G lake build`

## 4. Required Pre-PR Verification
Run and pass all of the following before submitting a PR:
```bash
python3 scripts/ci_audit.py --check-links
lake env lean <each_new_or_modified_lean_file>
lake build 2>&1 | tee build.log
python3 scripts/ci_audit.py --check-axioms build.log
rm -f build.log
python3 -m py_compile scripts/*.py
```
If you add a new research module, also add a concise report under `research/` and update [`research/LEDGER.md`](research/LEDGER.md) and [`docs/STATUS.md`](docs/STATUS.md).
