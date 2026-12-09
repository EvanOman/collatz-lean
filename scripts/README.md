# Verification & Certificate Scripts

This directory contains exact-arithmetic Python 3 and C11 scripts supporting the Lean 4 formalizations and computational experiments in [`Collatz/`](../Collatz/) and [`research/`](../research/), plus the repository's CI audit script.

## Key Scripts

- **[`ci_audit.py`](ci_audit.py)** (Python 3 stdlib only, `< 2s`):
  - Verifies [`Collatz/Statement.lean`](../Collatz/Statement.lean) matches the frozen SHA-256 (`9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`).
  - Strips Lean comments/strings across all `.lean` files and fails on any `sorry`, `admit`, `native_decide`, or custom `axiom` declaration.
  - Verifies every `.lean` module under `Collatz/` is imported in [`Collatz.lean`](../Collatz.lean).
  - Enforces targeted Mathlib imports (blocking monolithic `import Mathlib` outside a fixed legacy allowlist of 7 early modules).
  - Enforces repository hygiene (no telemetry logs or `/home/` absolute paths in tracked files).
  - Supports `--check-axioms <build.log>` to verify that every `#print axioms` output uses only subsets of `{propext, Classical.choice, Quot.sound}` and `--check-links` to verify relative links in top-level docs.

- **`theory_t*.py`**: Exact-arithmetic certificate generators and numerical verification scripts for [`Collatz/Theory/`](../Collatz/Theory/) (`T11`–`T15`, `T14C`).
- **`wave<N>_<track>.py`**: Exact-arithmetic (`int`, `fractions.Fraction`) experimental and certificate-verification scripts for Waves 1–15.
- **`wave9_*.c`, `wave10_*.c`**: Exact unsigned 64/128/256-bit integer C11 scanners (with explicit overflow guards and zero floating-point arithmetic) for high-volume exhaustive censuses in Waves 9 and 10.

## Running Scripts

```bash
# Run repository static audit and documentation link check
python3 scripts/ci_audit.py --check-links

# Verify all Python scripts compile cleanly
python3 -m py_compile scripts/*.py

# Example: run Wave 15 exact-arithmetic verification scripts (stdlib only)
python3 scripts/wave15_15b.py
python3 scripts/wave15_15c.py
python3 scripts/wave15_15d.py
python3 scripts/theory_t15.py
```

Most recent scripts (`theory_t11`–`t15`, `wave11`–`wave15`) require only the Python 3 standard library. A few earlier scripts (`wave4_4c.py`, `wave9_9b.py`, etc.) optionally use NumPy/SciPy/GLPK for auxiliary censuses; see the individual report under [`research/`](../research/) for details.
