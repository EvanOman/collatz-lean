# Community Contributions Ledger (`Collatz/Contrib/`)

This ledger tracks merged and incoming external contributor waves under `Collatz/Contrib/<Handle>/Wave<k>/`.

- **Why a separate ledger?** Appending here instead of editing [`research/LEDGER.md`](LEDGER.md) eliminates merge conflicts across concurrent external PRs.
- **Workflow & reconciliation:** See [`AGENTS.md`](../AGENTS.md) and [`CONTRIBUTING.md`](../CONTRIBUTING.md) for the wave-based contribution workflow, handle-scoped namespace (`Collatz/Contrib/<Handle>/Wave<k>/`), and **Two-Stage Reconciliation Protocol**.
- **Current frontier & killed routes:** Check [`docs/STATUS.md`](../docs/STATUS.md) before starting a new wave.

### Status Key
- **`Pending Stage 2`**: Merged into `main` under `Collatz/Contrib/<Handle>/Wave<k>/` (Stage 1 complete); queued for the next core maintainer Reconciliation & Red-Team Tension Pass.
- **`Reconciled in Wave <N>`**: Stress-tested and integrated in core Wave `<N>`, with Elimination Filter synced in [`docs/STATUS.md`](../docs/STATUS.md) and milestones rolled up into [`research/LEDGER.md`](LEDGER.md).
- **`Promoted to Theory`**: Foundational tools promoted or re-exported into [`Collatz/Theory/`](../Collatz/Theory/) with attribution (backward-compatible re-exports preserved in `Collatz/Contrib/`).

---

## Contrib Waves

| Handle / Wave | PR | Lean Modules | Theorems | Headline Verified Results & Barriers | Reconciliation Status |
|---|---|---|---|---|---|
| `EvanOman / Wave1` | Pending | None | 0 Lean | [CSR metric correction](contrib/evanoman/wave1/csr-metric.md): exponential order in the zero count; [scope and exact checks](contrib/evanoman/wave1/redteam.md). Paper argument only. | Awaiting review |
<!-- Example row (uncomment and replace with your wave details):
| `Alice / Wave1` | `#42` | `Collatz/Contrib/Alice/Wave1/SharpPade.lean`, `Collatz/Contrib/Alice/Wave1/RedTeam.lean` | `38` | `LEAN_CHECKED`: tightened two-log Padé cofactor bound to `M^{6.5}`; Red-Team showed pair factor remains `> 2.3958` at `2^71` (`OPEN_OBSTRUCTION`). Report: `research/contrib/alice/wave1/redteam.md` | `Pending Stage 2` |
-->
