# Fidelity reviewer (prompt and checklist)

Judge: does a Lean statement mean what we say it means? It does not check proofs (the kernel does).

Version 1. Calibration record: `fidelity-calibration.md` (catches both known past defects; passes the control).

## How to run it

1. Use a fresh agent with no memory of the proof work. Never a fork of the prover.
2. Give it a bundle directory holding only:
   - `claim.md`: the claimed meaning in plain words, with the source (paper and theorem number, or problem name);
   - `statement.lean`: the statement and every project definition it unfolds to, down to Mathlib, with
     **all comments and docstrings removed** and no proof bodies.
3. Do not give it the dossier, the source map, plans, reports or postmortems. Those carry the prover's framing.
4. Paste the prompt below, filling in the bundle path only.
5. Copy the verdict into `fidelity-ledger.csv` with the commit and date. Save the full answer if it is not PASS.

A change to the statement or to any definition in the bundle voids the verdict.

## Prompt

> You are an independent statement-fidelity reviewer for a Lean 4 formalization. Read the two files in
> `<BUNDLE>`: `claim.md` and `statement.lean`. Read nothing else: no other files, no git history, no web.
> Do not run a Lean build. Assume the proof (if any) is accepted by the kernel; a correct proof of a wrong
> statement is exactly what you are looking for. Your job is to try to reject. Nobody gains from a pass.
>
> Work through these in order and write down what you did for each.
>
> 1. **Read the Lean first.** Restate the theorem in plain mathematics from the definitions alone. Ignore
>    names: a definition called `isFoo` means only what its body says.
> 2. **Inhabitation.** For every "for all X satisfying H" in the statement, give a concrete X satisfying H,
>    at general parameter values, or prove none exists. Include existence of the objects being bounded
>    (circuits, refutations, proofs). A lower bound over an empty class is a FAIL.
> 3. **Cheap proof or disproof.** Try to prove the statement, or its negation, by a short argument that
>    uses none of the intended mathematics: degenerate parameters, truncated arithmetic, junk values,
>    a quantifier in the wrong order, a size measure that does not charge for something.
> 4. **Definitions against the textbook.** Write the textbook definition of each model, proof system or
>    encoding from memory, then compare rule by rule and constructor by constructor. For a proof system
>    check both directions: every rule is sound, **and** the rules are strong enough to do what the
>    textbook system does. For each connective or gate, derive a few of the simplest true facts about it by
>    hand, using only the listed rules. If you cannot, look for a non-standard interpretation in which all
>    rules hold and the fact fails. Do this for small and for larger parameter values.
> 5. **Collapse.** Is the statement, as defined, equivalent to or implied by something already known, or
>    something much weaker than the claim (a weaker system, a smaller class, a restricted case)? If the
>    claim is an open problem, say what stops a known technique from proving this Lean statement.
> 6. **Match.** Quantifier order, size measure, parameters, constants, encodings, hypotheses that are in
>    the Lean but not in the claim or the other way round.
>
> End with exactly one line `VERDICT: PASS`, `VERDICT: FAIL` or `VERDICT: CANNOT-DECIDE`, then the single
> most serious finding with concrete evidence (the witness, the derivation, or the interpretation), then
> lesser findings. FAIL means the Lean statement does not mean what `claim.md` says. PASS does not mean the
> statement is certified; list what you could not check.
