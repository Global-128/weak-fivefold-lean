# Conclusion and scope

Suppose the marked cluster at one site admits a fivefold rotation. Lemma A1 supplies a common model of all the clusters and a positive length scale. Short edges in that model have the three exhaustive patterns described in the introduction.

If there are short edges on both rays, C1 gives a contradiction. If they form dimers, G1 gives a contradiction. In the remaining case A6 forces every unit ring to have side one, and B8 excludes the five exterior centers obtained in B7. This proves the main theorem. $\square$

## Local symmetry and the scope of the result

The argument uses only rotations of sites known to lie in the relevant closed cluster. In particular, F2 transports a configuration of two dimers by applying the rotations separately at the ends of a short edge. A rotation preserving an entire infinite point set is never assumed.

Theorem 4.4 of Dolbilin, Garber, Leopold and Schulte treats a cluster group containing the icosahedral rotation group. Our hypothesis concerns a single fivefold axis. The icosahedral configurations in Chapter B arise from unit contacts at several sites. Their centers need not be sites of $X$. We make no assertion about the stronger conjectures for arbitrary Delone sets or the sharp regularity radius.

## Formal statement and verification

The theorem named `Fivefold.weak_fivefold` in `Solution.lean` proves the proposition fixed in `Challenge.lean`. The formal development keeps the positive length scale explicit. The divisions by this scale correspond to choosing unit length in A1. The formal argument also retains the two possible cyclic labels in each local coordinate frame.

The companion theorem map identifies the supporting declarations for each numbered assertion. The verification report describes the kernel checks and the separate comparison of the two proof assemblies. The prose and the translation of geometric terminology into the formal statement remain subject to independent review.

## References

1. N. Dolbilin. [Local Groups in Delone Sets](https://arxiv.org/pdf/2011.00558#page=4). Section 2, Conjecture 3.
2. N. Dolbilin, A. Garber, U. Leopold and E. Schulte. [On the regularity radius of Delone sets in three dimensions](https://arxiv.org/pdf/1909.05805#page=13). Theorem 4.4.
