# Euclidean floor sum

Executable Euclidean floor summation and exact counting of affine residue
windows, formally verified in Lean 4.36.0. This package only uses ordinary
integer arithmetic; it needs no modulus factorization or whole-period enumeration.

For n >= 0 and m > 0, signedFast n m a b computes

    sum over 0 <= i < n of floor((a*i+b)/m).

For signed start, slope and intercept, signedWindow counts exactly

    { 0 <= i < n : lo <= (a*(start+i)+b) mod m < hi },

where 0 <= lo <= hi <= m and the remainder is in [0, m). Apart from requiring
a positive modulus, there is no assumption of primeness or coprimality.
The result handles zero-length queries, zero slopes, modulus one, and
full or empty windows. No optimization of residue class placements is
involved.

## Quick check

Use Lean 4.36.0 through elan. This package includes a Lake manifest pinning
Mathlib to fc4f59e577feb1a4956671bc04ac18aaaf8cd842 along with its dependencies.

    elan toolchain install leanprover/lean4:v4.36.0
    lake exe cache get
    lake env lean --trust=0 EuclideanFloorSum.lean
    python -B verify.py

The first two commands need access to the official toolchain and dependency
caches. With dependencies already available, the last two are offline.
The strict Lean command checks all the theorems and the numeric kernel
fixtures. The independent Python oracle compares the recurrence with exact
enumeration and full-period identities; Python 3.10 or later is enough.

Run lake build to make the library available to other Lean files in this package. Import EuclideanFloorSum. For example:

    import EuclideanFloorSum
    open EuclideanFloorSum

    #eval signedFast 11 13 (-8) 23
    #eval signedWindow 31 17 (-9) (-14) 26 3 12

These evaluate to -20 and 16 respectively. The file includes proof-bearing
versions of both examples.

## Theorem inventory

All names below are in the EuclideanFloorSum namespace.

| Name | Meaning |
| --- | --- |
| floor_normalize | Extract quotient contributions from the slope and intercept. |
| normalized_swap | Count the same finite lattice region with exchanged axes. |
| fast_correct | The terminating natural algorithm equals the literal floor sum. |
| successive_fast_moduli_halve | Two Euclidean divisor reductions yield a divisor below half of the previous one. |
| signedFast_correct | Exact finite floor sum for signed integer slope and intercept. |
| fastBelow_correct | Exact number of residues below a threshold. |
| fastWindow_correct | Exact number of residues in a half-open residue window. |
| signedWindow_card | Exact cardinality for signed starts, slopes and intercepts. |

For the swap identity, after quotient extraction let
q = floor((a*n+b)/m) and r = (a*n+b) mod m. Double counting an integer
lattice rectangle transforms the remaining sum F(n,m,a,b) into F(q,a,m,r).
The next modulus is the normalized slope. The formal halving result concerns
the number of modulus reductions, not the bit cost of integer arithmetic.

License: MIT.
