# Conclusion and scope

Suppose the marked cluster at one site admits a fivefold rotation. Lemma A1 supplies a common model of all the clusters and a positive length scale. Short edges in that model have the three exhaustive patterns described in the introduction.

If there are short edges on both rays, C1 gives a contradiction. If they form dimers, G1 gives a contradiction. In the remaining case A6 forces every unit ring to have side one, and B8 excludes the five exterior centers obtained in B7. This proves the main theorem. $\square$

## Local symmetry and the scope of the result

The argument uses only rotations of sites known to lie in the relevant closed cluster. In particular, F2 transports a configuration of two dimers by applying the rotations separately at the ends of a short edge. A rotation preserving an entire infinite point set is never assumed.

Dolbilin [1] asks whether a fivefold axis can occur when all pointed $2R$-clusters are congruent. In that setting, Theorem 4.4 of the preprint [2] excludes a cluster group containing the full rotation group of an icosahedron. The journal version is listed separately as [3]. A single fivefold axis generates a smaller group. Here the icosahedra in Chapter B arise from unit contacts at several sites. Their centers need not belong to $X$.

Shtogrin [4] discusses Dolbilin’s question and uses a shortest off-axis segment in the analysis of an axis of order six. In A1 we use the least off-axis distance as our unit. Every shorter edge must be axial at both ends, while the fivefold rotation puts each nearest off-axis neighbor on a regular pentagon.

For an arbitrary three-dimensional Delone set, Dolbilin and Shtogrin [5] show that sites at which all local rotations have order at most six form a Delone set. That bound still allows order five. The congruence hypothesis used here lets us transfer a single local rotation to every site. The stronger conjectures for arbitrary Delone sets and the sharp regularity radius remain outside the scope of this proof.

Dolbilin’s survey [6, §7] states the conjecture at radius $2R$ as Conjecture 7.1. Theorem 7.6 there assumes congruence of the pointed $4R$-clusters and rules out rotations of order five in their groups $S_x(4R)$. A footnote cites work in preparation. Our theorem implies this result because both the congruences and any such rotation restrict to the concentric $2R$-clusters. The $2R$ formulation requires no extension of either map.

## Formal statement and verification

The theorem `Fivefold.weak_fivefold` in `Solution.lean` proves the proposition fixed in `Challenge.lean`. The formal development keeps the positive length scale explicit. The divisions by this scale correspond to choosing unit length in A1. The formal argument also retains the two possible cyclic labels in each local coordinate frame.

The [theorem map](https://github.com/Global-128/weak-fivefold-lean/blob/v0.3.1/docs/THEOREM_MAP.md) identifies the Lean lemmas for each numbered assertion. Comparator checks the solution against two targets. The standalone statement in `PalomarChallenge.lean` contains one `sorry` in place of a proof. The proof modules never import this template. The second target, `Reference.lean`, assembles the theorem separately from shared geometric lemmas. Independent human review of the argument and its [coordinate formulation](https://github.com/Global-128/weak-fivefold-lean/blob/v0.3.1/Challenge.lean) remains open.

## Contributions and revision history

Global-128 initiated the project, chose the research direction, organized the work, set the verification requirements and made the publication decisions. As project author and maintainer, Global-128 accepts responsibility for the published work. AI assistants developed the mathematical argument, wrote the Lean formalization and manuscript, and ran the recorded checks. Global-128 makes no claim to have personally derived the proof, written the Lean code or reviewed the mathematics.

The [initial public version](https://github.com/Global-128/weak-fivefold-lean/tree/e943a4611ee1e547d742775ac86a2a30928d48bf) includes the revised arguments in A4, C2 and F1–F3. Version 0.3.0 adopted Lean’s module system and retained the theorem and Chapters A–G of version 0.2.0. Version 0.3.1 records the project author’s role and responsibility. The proof is unchanged. The [literature search](https://github.com/Global-128/weak-fivefold-lean/blob/v0.3.1/PRIORITY.md) leaves priority open. This draft claims neither peer review nor Palomar registration.

## References

1. N. Dolbilin. [Local Groups in Delone Sets](https://arxiv.org/pdf/2011.00558#page=4). arXiv:2011.00558 (2020), §2, Conjecture 3, p. 4.
2. N. Dolbilin, A. Garber, U. Leopold and E. Schulte. [On the regularity radius of Delone sets in $\mathbb R^3$](https://arxiv.org/pdf/1909.05805#page=13). arXiv:1909.05805 (2019), Theorem 4.4, p. 13.
3. N. Dolbilin, A. Garber, U. Leopold, E. Schulte and M. Senechal. [On the Regularity Radius of Delone Sets in $\mathbb R^3$](https://doi.org/10.1007/s00454-021-00292-6). *Discrete Comput. Geom.* **66** (2021), 996–1024.
4. M. I. Shtogrin. [On a convex polyhedron in a regular point system](https://doi.org/10.1070/IM9265). *Izv. Math.* **86** (2022), 586–619.
5. N. Dolbilin and M. Shtogrin. [Local groups in Delone sets in the Euclidean space](https://doi.org/10.1107/S2053273322007549). *Acta Cryst. A* **78** (2022), 452–458.
6. N. P. Dolbilin. [Local Theory of Regular Systems and Delone Sets](https://doi.org/10.1134/S008154382402007X). *Proc. Steklov Inst. Math.* **325** (2024), 120–135. [Russian original](https://doi.org/10.4213/tm4397), *Trudy Mat. Inst. Steklova* **325** (2024), 129–145, §7, pp. 143–144.
