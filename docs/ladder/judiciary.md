# The judiciary: who rules on what

Adopted: option (b), "codify and harden". There is no propose, score and select loop. Judges only rule on
work; none of them generates it.

A result is **accepted** when it passes the mechanical judges and the owner merges it. It is **faithful to
the literature** only as far as the fidelity ledger says, and by whom.

| Judge | Rules on | Its ruling | Cannot catch |
|---|---|---|---|
| **Lean kernel** (`lake build`) | Is the proof correct for the statement as written? | Final | A wrong, weak or empty statement. A wrong definition. |
| **Axiom gate** (`scripts/check_axioms.sh` step 3) | Do listed declarations use only `propext`, `Classical.choice`, `Quot.sound`? | Final for listed names | Declarations not on the list. A statement changed under the same name. |
| **Sorry quarantine** (step 2) | Is there a `sorry` outside Frontier work? | Final. Today it is **file-level and textual**: a file that merely contains the word "Frontier" passes whole | A stray `sorry` in such a file. Fix designed in `gate-hardening-design.md`, not built. |
| **Statement lock** (designed, **not built**) | Did a pin or headline statement, or a definition under it, change? | Blocks until the owner signs | Whether the locked statement was right in the first place |
| **Fidelity reviewer** (`fidelity-reviewer.md`) | Does the Lean statement mean what we claim? | Screen. FAIL blocks a claim until answered; PASS does not certify | Errors in its own memory of the literature. Subtle constant or encoding gaps. It is calibrated on only two known defects. |
| **Red team** (agent told to break the result) | Can the statement be proved trivially, or an approach be killed by a known barrier or upper bound? | Advisory. A concrete counterexample is decisive | An attack it did not think of |
| **Outside expert** | Is this the mathematics, and is it new? | Highest authority on meaning and novelty | What they were not shown (the reports so far read documents, not the Lean) |
| **Owner** (human gate) | Adopt or kill a rung, accept a prose proof, merge, push, change the lock | Final on what the project does and claims | Mathematical errors the judges above missed |

## Rules

1. A proof agent never judges its own statement. The fidelity reviewer starts fresh and sees only the claim
   and the comment-free definitions.
2. **Changing the statement lock needs the owner's sign-off**, every time. No agent can approve it.
3. A verdict belongs to one statement at one commit. If the statement or a definition under it changes, the
   verdict is void.
4. Every defect found later becomes a calibration case: the reviewer must catch it before its verdicts
   count again (`fidelity-calibration.md`).
5. Disagreement goes up: to the outside expert on meaning, to the owner on action. The kernel is never
   overruled, and it is never evidence about meaning.
6. No judge says anything about progress on R4 itself. `r4_target` is open.

Records: `fidelity-ledger.csv` (verdicts); `statement-fidelity-dossier.md` and `theorem-source-map.md`
(the prover's own account, which is evidence and not a verdict).
