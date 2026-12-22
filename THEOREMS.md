# Guide to the Lean proofs

The links below follow the order of Sec. 7 of *On the Complexity of the Skolem Problem*. All 14 declarations belong to the Lean namespace `Skolem`. To start with the conclusions, see [the deterministic description](lean/checks/LinearZeroSet.lean) and [the randomised listing](lean/checks/RandomisedZeroSet.lean).

Let $u$ be an integer linear recurrence sequence satisfying

$$
u_{n+N}=\sum_{i=0}^{N-1} c_i u_{n+i}\qquad(n\ge 0).
$$

As in the paper, take $N\ge 1$ and $c_0\ne 0$. The supplied recurrence need not be minimal. We allow repeated roots and the identically zero sequence. Group the $m$ distinct characteristic roots into $k$ classes, putting two roots together if their ratio is a root of unity. Write $z_C(n)$ for the sum of the terms belonging to class $C$ in the exponential-polynomial formula for $u_n$.

A zero is **simultaneous** if every $z_C(n)$ vanishes. All other zeros are **exceptional**. This distinction explains why a short initial search can be useful even when there are isolated zeros very far out.

## How far do we have to search for exceptional zeros?

Let $M$ be the maximum of $2$ and the absolute values of the coefficients and initial terms. Write $\nu(t)=\lceil\log_2(t+1)\rceil$ and $L=N+2+\nu(M)$, called [`lrsSize`](lean/checks/RecurrenceBounds.lean) in Lean.

| Declaration | What it proves |
|---|---|
| [weakManyTermAbcSkolem](lean/checks/WeakManyTermAbc.lean) | Suppose between $2$ and $k$ terms in a number field of degree at most $k!$ sum to zero, with no nonempty proper subsum zero. Lemma 3.1 bounds the absolute logarithmic height of every ratio of terms. Lean divides Mathlib’s relative logarithmic height by the field degree. |
| [exceptional_zero_linear](lean/checks/LinearExceptional.lean) | Every exceptional zero has $k\ge2$ and index $n\le H=F(k)N^4L$, with $F(k)\le 2^{2^{513k\nu(k)}}$ (Thm. 1). Set $H=0$ if $k=1$. |
| [linearScan_le_fixed_order](lean/checks/LinearZeroSet.lean) | For every $d$ there is an explicit constant $C_d$ such that if $N\le d$, the scan inspects at most $C_d L$ terms, counting both endpoints. |

## How do we find all the other zeros?

Put $P=\operatorname{lcm}(1,\ldots,2m^4)$. On each residue modulo $P$, the detector sequence $w$ below is a polynomial in the progression index.

| Declaration | What it proves |
|---|---|
| [exists_detection_recurrence](lean/checks/DetectionRecurrence.lean) | There is a nonnegative integer sequence $w$ of order at most $N^4$ whose zeros are precisely the simultaneous zeros of $u$. Its characteristic polynomial divides $(X^P-1)^{2N^2}$ (Thm. 2). |
| [torsionImage_center_finrank](lean/checks/ImageAlgebra.lean) | The centre of the image algebra of the rational projector has dimension $k$ over $\mathbb Q$. This lets us count the classes without computing the roots. |
| [full_zero_set_linear](lean/checks/LinearZeroSet.lean) | The initial scan and rational polynomials of degree below $N^4$ give an exact [disjoint union of points and infinite arithmetic progressions](lean/checks/ZeroList.lean) (Thm. 3). |
| [point_test_by_detector_linear](lean/checks/ModularHorizon.lean) | To test a given index, test $u_n$ for $n\le H$ and $w_n$ otherwise (Thm. 4). |

The scan-length and full-zero-set theorems also cover $c_0=0$. They shift past the multiplicity of the zero root, include the skipped terms in the scan, and return indices in the original sequence.

## Why does a finite search suffice for the randomised listing?

Choose $b$ at least the detector order, with $2^b$ bounding $P$ and the magnitudes of its coefficients and initial terms. Put $B=2^{5b^2+4b+1}$ and $U=\max(H,B)$.

| Declaration | What it proves |
|---|---|
| [torsion_residue_witness](lean/checks/TorsionWitness.lean) | Each residue containing a detector zero has one below $B$, using the numerical estimate in the same file (Lem. 5.1). |
| [torsion_late_residue](lean/checks/ModularLate.lean) | A detector zero at or beyond $B$ forces its whole residue class to vanish (Lem. 5.1). |
| [modular_horizon](lean/checks/ModularHorizon.lean) | If $u$ has a zero, it has one in $[0,U]$ (equation (15)). |
| [modular_late_progression](lean/checks/ModularLate.lean) | If $u_n=0$ and $n>U$, then $u_{n+jP}=0$ for every $j\ge0$. |
| [modular_finite_branch](lean/checks/ModularFiniteBranch.lean) | On each progression of the [modular search](lean/checks/ModularListing.lean) that does not vanish identically, at most $N-1$ candidates suffice to include every zero. All these zeros occur by index $U$. |
| [Circuit.screen_correct](lean/checks/ModularBatch.lean) | With the prescribed sample size, testing all candidates with the same random moduli retains every true zero. The probability of retaining even one false positive is at most $e^{-1}$. |
| [randomised_zero_set](lean/checks/RandomisedZeroSet.lean) | The one-sided guarantee holds for the entire, possibly infinite, zero set (Thm. 5). Every reported progression is correct. Only the finite list of points can contain errors. |

The modular search uses a stride $q$ which can differ from $P$. A zero beyond $U$ would recur at intervals of $qP$ on the same progression, contradicting the finite bound there unless the progression vanished identically.

## Scope

Lean verifies the mathematical constructions, bounds, and correctness claims above. The formal projector tests orders up to $2N^4$, selecting the same blocks as the paper’s $2m^4$ test. Lean uses bounded search for integer roots, classical choice for some digit-search witnesses, and arithmetic expressions for the modular tests. The paper gives the efficient implementations, including finite differences and shared circuit gates, and proves the time and space bounds in English.
