# Verification boundary for Family 006

Use Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. In the repository use `lean/` at the root. In the source archive it is adjacent to `support/`. Obtain dependencies as needed with `lake exe cache get` in that directory.

```sh
lake build PureKleeneFrege PureKleeneFrege.AxiomAudit
lake env lean PureKleeneFrege/AxiomAudit.lean
```

The second command produces `lean.log`. The library has 15 modules including the audit, plus the entry point. The audit type-checks 17 interfaces and the three single-line optimality equivalences, inspects the original 12 spellings and prints the dependencies of the 17 canonical targets. The allowed set is propext, Classical.choice and Quot.sound. The source check rejects proof holes and custom axiom declarations. The compiled proof terms are the evidence for these statements. There is no automatic proof that the prose translates to the same statements.

## Statement checks

- Core and Soundness give the list rules, proof membership rule, semantic soundness and target-size floor. Both big operators preserve a singleton and use top for the empty conjunction and bottom for the empty disjunction. No inhabitance or decidable equality on variables is assumed.
- ExcludedMiddle gives an existential witness with an equality, plus the looser 1000(|A| + 1) interface. The old `OG.Slem_placeholder` remains available. Consult the final section of the paper and the compatibility checks in AxiomAudit for the remaining names.
- ConjunctionStep and DisjunctiveSyllogism give improved sufficient budgets and recover the original bounds. ListConjunction sums the pointwise costs with multiplicity and adds 6N². BigOrMemIntro requires a budgeted proof of the member. DeductionCore produces a single proof containing all the lifted formulas and makes no size claim.
- The independent arithmetic pass reads the displayed construction lists from Lean and totals their formula sizes. Run `python3 support/experiment.py` from the paper directory for the archived `experiment.log`. Its finite checks do not compile proofs. Add `--lean` to require the build and axiom checks.

No minimality, completeness, proof-search bound, Frege lower bound beyond the target length, or priority claim follows from these checks.
