# Verification boundary — Family 004

**Status:** paper proof + archived finite experiment; no independent proof audit and no Lean top-line formalization.

## Archived artifacts

- `../build/source/main.tex`: current manuscript source.
- `experiment.py`: finite exact-count experiment. Divisibility, integer square roots, parameter ranges, and window membership are decided with integer arithmetic; floating point is used only for displaying the closed-form constant and ratios.
- `experiment.log`: recorded output for \(\lambda=3,4,5,6\) and \(X=10^4,10^5\).

## What the experiment establishes

It records finite counts and checks that the normalized values are numerically consistent with the proposed leading coefficient for the selected parameters. It does not establish the asymptotic, the error term, the endpoint-strip estimate, or originality.

## Required independent checks

1. Verify the ordered collision parametrization and its uniqueness, including the \(u=v\) case.
2. Verify the factor 4 in the ordered-energy identity and the conversion to multiplicity 8 when \(u\ne v\).
3. Verify the CRT density formula.
4. Verify compactness/regularity of the positive support of the lattice-sum weight and the stated Riemann-sum error.
5. Prove the endpoint strips contain \(O_\lambda(\sqrt X)\) parameter pairs and each contributes at most \(O_\lambda(\sqrt X)\) windows.
6. Verify the approximation to the number of admissible \(n\) uniformly, including the floor and both dyadic endpoints.
7. Independently evaluate the main integral and every coefficient in \(C(\lambda)\).
8. Search for prior mean-value asymptotics for additive energy of squares in moving short intervals.

No verification result beyond the archived finite output is claimed in this file.
