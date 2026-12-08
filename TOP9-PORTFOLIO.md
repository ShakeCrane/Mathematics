# Top-9 research portfolio — 8 December 2026

This is a quality-ranked portfolio, not a quota. Six candidates currently survive an initial mathematical-value screen. Slots 7–9 are deliberately vacant. A vacant slot is preferable to a fabricated or derivative paper.

## Ranking

| Rank | Manuscript / direction | Current disposition | Why it survives | Main risk |
|---:|---|---|---|---|
| 1 | Sharp Window Variance, Range Topology, and Continuity of the Limiting Law for Multiplicative Singular Series | Public alphaXiv preprint; independent review pending | General random-squarefree-modulus law, sharp unattained extrema, atomless limiting distribution, three separated range bands, explicit finite-sample bound | Top-line infinite theorems are paper proofs, not Lean formalized; verify atomlessness and secondary-gap certificate independently |
| 2 | Critical-Scale Additive Energy of Short Intervals of Squares | New complete paper draft | Explicit asymptotic for mean nontrivial energy above the sharp square Sidon threshold, with a divisor-sum constant and O_lambda(X) error | New result needs a comprehensive priority search and an independent audit of endpoint strips and the error term |
| 3 | Exact Fourier Extremizers of Periodic Doubling Orbits | Existing research note | Exact modular Fourier extremizer classification, exceptional period four, sharp uniform gap, and asymptotic | Finite certificate through period 56 is computer-assisted and not Lean formalized; priority versus doubling-map optimization is open |
| 4 | Cutoff for Directed Dyadic Random Walks on Mersenne Cycles | Existing research note | Directed, nonlazy walk on all Mersenne moduli; proves a total-variation cutoff candidate | Hough (2017), Theorem 1.11 has the same leading constant for a symmetric lazy power-of-two walk on prime cycles; the present model extension must be carefully distinguished; overlaps technically with rank 3 |
| 5 | Sharp Localization Thresholds for Four-Term Cubic Collisions | Existing research note | Sharp sqrt(3/2) lower-limit threshold for unequal-linear-sum four-versus-four equal-cube collisions in centered intervals, with an explicit separated family | Must ensure the restricted collision notion is compelling and search the broader equal-sums-of-four-cubes literature; distinct from two-versus-two Sidon problems |
| 6 | Eventual Polynomial Rigidity of Positive Tuples from Their Lower Moments | New general-m theorem draft | General m-tuple theorem with explicit coefficient threshold and a clean generating-function proof | May be a useful lemma rather than an independent paper; exact prior art is not established; general m proof is not formalized |

## Deliberately vacant slots

| Rank | Candidate family screened out | Reason for not presenting it as a paper |
|---:|---|---|
| 7 | Quartic local rigidity in a short interval (GB-33406b4466) | A valid-looking local lemma, but currently no broader theorem or independent paper-scale contribution |
| 8 | Low-support polynomial collision degeneracy (GB-f0a35fdcf2) | Primarily a combinatorial encoding/counting bound; not yet a standalone mathematical result |
| 9 | Inverse-window middle-moment and signed Mertens-transfer routes | The inverse-window route still lacks its middle-frequency second-moment estimate; the Mertens transfer reuses external/upstream inputs and is not an originality-cleared result |

## Overlap and disposition notes

1. Ranks 3 and 4 share the same binary-orbit Fourier framework. They are listed separately because their top-line claims are different (extremizer classification versus total-variation cutoff), but Gemini should explicitly decide whether they should be merged into one stronger paper.
2. Rank 1 is already publicly posted at alphaXiv: https://www.alphaxiv.org/pdf/2612.multiplicative-singular-series-window-variance. It is a public preprint, not a peer-reviewed acceptance.
3. Rank 2 complements, but does not claim to improve, the square Sidon threshold proved by Garaev–Garayev–Konyagin (2026).
4. No manuscript should be promoted to READY_FOR_SUBMISSION solely because its LaTeX compiles or an auxiliary Lean file compiles. The top-line theorem must be independently checked.

## Current verification ledger

- Rank 1: exact Python checks and auxiliary Lean declarations pass; top-line analytic theorems are not Lean formalized.
- Rank 2: exact finite enumeration passes for the recorded test cases; asymptotic and O_lambda(X) proof are paper-only.
- Rank 3: finite certificate and auxiliary Lean checks are archived; full extremizer theorem is not Lean formalized.
- Rank 4: auxiliary Lean checks only; cutoff theorem is paper-only.
- Rank 5: 18 auxiliary Lean declarations; limiting threshold statement is paper-only.
- Rank 6: general m theorem is paper-only; triple specialization exists in a separate research-workspace Lean file, not yet archived in this repository.

Last updated: 8 December 2026.
