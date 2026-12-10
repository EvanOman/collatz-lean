# Research Reports & Ledger

This directory contains the human-readable mathematical write-ups, literature audits, red-team analyses, and chronological proof ledger accompanying the Lean 4 formalizations in [`Collatz/`](../Collatz/).

> **Distinction between prose and proofs:** The source of truth for every formal theorem is the kernel-checked Lean code under [`Collatz/`](../Collatz/) (verified by `lake build` and [`scripts/ci_audit.py`](../scripts/ci_audit.py)). The Markdown files here summarize proof architectures, computational evidence, negative results, and open frontiers.

## Epistemic Status Tags Used Across Reports

- **`LEAN_CHECKED`**: Kernel-checked by Lean `v4.36.0` (`lake build`) with EOF `#print axioms` restricted to `[propext, Classical.choice, Quot.sound]`.
- **`COMPUTATIONAL_EVIDENCE`**: Exact integer / rational (`int`/`Fraction` or checked C) calculation reproducible from [`scripts/`](../scripts/), outside the Lean kernel unless explicitly certified inside Lean.
- **`OPEN_OBSTRUCTION`**: Formally isolated mathematical bottleneck that remains unproved.
- **`KILLED`**: Proof mechanism falsified by a control map (`3n-1`, `3n+d`, `5n+1`), explicit counterexample, or Lean impossibility theorem.

## Directory Layout

| Path | Contents |
|---|---|
| [`LEDGER.md`](LEDGER.md) | Master chronological ledger of all 15 core research waves, Theory tracks `T1–T15` + `T14C`, and verified theorem counts |
| [`CONTRIB_LEDGER.md`](CONTRIB_LEDGER.md) | Append-only ledger for external contributor & agent waves (`Collatz/Contrib/<Handle>/Wave<k>/`), reconciled into `LEDGER.md` in Stage 2 |
| [`theory/`](theory/) | Technical write-ups for standalone reusable infrastructure modules in [`Collatz/Theory/`](../Collatz/Theory/) (`t1`–`t15`, `t14c`) |
| [`literature/`](literature/) | [`01-recent-advances-2019-2026.md`](literature/01-recent-advances-2019-2026.md) — audited survey of 2019–2026 Collatz literature (Tao, Hercher, Bařina, Krasikov–Lagarias, Mazur, etc.) |
| [`wave1/`](wave1/) .. [`wave15/`](wave15/) | Core wave-by-wave research reports, cycle/divergence forcing logs, and Red-Team (`*d-redteam.md`) barrier audits |
| `contrib/<handle>/wave<k>/` | External contributor wave write-ups and Red-Team reports accompanying `Collatz/Contrib/<Handle>/Wave<k>/` (see [`AGENTS.md`](../AGENTS.md) & [`CONTRIBUTING.md`](../CONTRIBUTING.md)) |

For a single structured overview of all 94 Lean modules, the consolidated **Elimination Filter**, and **High-Leverage Open PR Targets**, start with [`docs/STATUS.md`](../docs/STATUS.md).
