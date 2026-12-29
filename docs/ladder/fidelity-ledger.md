# Fidelity ledger

Data: `fidelity-ledger.csv`, one row per artifact and judge. Judges are defined in `judiciary.md`.

| Column | Meaning |
|---|---|
| `artifact` | Fully qualified Lean name |
| `kind` | `headline` (a proved result we cite) or `pin` (an open `sorry` target) |
| `source` | What we claim it states |
| `judge` | `prover-dossier`, `fidelity-reviewer-v1`, `outside-referee-1`, `outside-referee-2`, `red-team`, `expert`, `owner` |
| `verdict` | `PASS`, `FAIL`, `CANNOT-DECIDE`, `objections-answered`, `described`, `not-run`, `void` |
| `commit`, `date` | Where and when the verdict was given (blank if unknown) |
| `evidence` | File holding the argument |

Rules:

- `described` and `not-run` are not verdicts. `objections-answered` means the team answered; the referee has
  not agreed that the answer is enough.
- A verdict becomes `void` when the statement or a definition under it changes. The statement lock
  reports such a change; verdicts older than the lock are checked by hand (`git log <commit>.. -- <files>`).
- Add a row when a judge rules; do not overwrite an older one.
- Kernel and axiom results are not recorded here. The gate recomputes them on each run.

Seeded 2026-12-29 at `6bee96e` from the dossier, the theorem-to-source map and the two referee reports.
Pins and headline results added after those documents are listed with no prover account.
