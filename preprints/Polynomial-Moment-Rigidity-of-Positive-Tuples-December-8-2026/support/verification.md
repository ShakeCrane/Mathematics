# Verification boundary — Family 005

**Status:** paper proof only; independent proof and prior-art audits pending.

## Archived artifacts

- `../build/source/main.tex`: current general-m manuscript source.
- No experiment script or numerical evidence is claimed.
- No Lean source is included for this family.

## Formalization note

The manuscript states that a separate research-workspace Lean file treats the integer triple specialization. Because that source is not present in this repository, this is an author-reported lead only. It must not be described as a reproducible repository verification or as formalization of the general-m theorem.

## Required independent checks

1. Re-derive the identity for \(S_x(t)F_x(t)\) and the sign in the generating-function factorization.
2. Check the Newton-identity passage from equal lower power sums to equal lower elementary symmetric functions.
3. Check coefficient positivity and the injection proving \(w_{r+1}\ge B w_r\).
4. Check the leading-term domination, especially \(d=m\), an empty lower-coefficient sum, and the boundary \(B=1\).
5. Search symmetric-function, moment-problem, and Diophantine-rigidity literature for equivalent statements.
6. Decide whether the result is an independent paper or a useful lemma better incorporated elsewhere.

No independent verification result is claimed in this file.
