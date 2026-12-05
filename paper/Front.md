# Local fivefold symmetry in three-dimensional Delone sets

**A proof of Dolbilin’s weak fivefold conjecture**

**weak-fivefold-lean project** · Initiated and maintained by Global-128 · [Apache-2.0](https://github.com/Global-128/weak-fivefold-lean/blob/v0.3.0/LICENSE)

Public research draft 0.3.0 · 6 December 2026 · Lean 4 and Mathlib

[github.com/Global-128/weak-fivefold-lean](https://github.com/Global-128/weak-fivefold-lean) · [Corrections and questions](https://github.com/Global-128/weak-fivefold-lean/issues)

AI assistants developed the argument, wrote the manuscript and produced the Lean proof. Independent human review of the mathematics and the formal statement is pending.

## Abstract

Let $X$ be a Delone set in three-dimensional Euclidean space with covering radius $R$. We prove that if its closed $2R$-clusters are pairwise congruent by isometries matching their centers, no cluster admits a fivefold rotation about its center. We select an axis at each site and normalize the shortest off-axis distance to one. All shorter edges are axial. In their absence, pentagonal contact rings force icosahedral centers whose separation contradicts an angular bound. Short edges on both rays lead to a directed pentagon with incompatible projections. For isolated short pairs we obtain a quantitative height bound by composing local rotations and a half-turn at most four times. The same projection argument then forces unit-sided contact rings, which exclude isolated pairs. The proof is formalized in Lean 4 with Mathlib.

## The claim

Write $|p-q|$ for Euclidean distance. A set $X\subset\mathbb R^3$ is **Delone** if there is a number $\delta>0$ such that $|x-y|\ge\delta$ for all distinct $x,y\in X$, and there is a finite $b>0$ such that every point of space lies within distance $b$ of some element of $X$. Put
$$
R=\sup_{p\in\mathbb R^3}\inf_{x\in X}|p-x|,\qquad
C_x=X\cap\overline{B}(x,2R).
$$
A bounded subset of $X$ is finite, by packing disjoint open balls of radius $\delta/2$. Consequently the inner infimum is attained, including when it equals $R$. The outer supremum need not be attained.

**Main theorem.** Suppose that for all $x,y\in X$ there is an isometry $f$ of the ambient Euclidean space with $f(x)=y$ and $f(C_x)=C_y$. Then for every $x\in X$, no rotation through $2\pi/5$ about any line through $x$ preserves $C_x$.

This is Conjecture 3 in [Dolbilin, *Local Groups in Delone Sets*, p. 4](https://arxiv.org/pdf/2011.00558#page=4). Dolbilin restates it as Conjecture 7.1 in §7 of [6]. A rotation by $4\pi/5$ or either inverse generates the same cyclic group. Reflections are allowed in the maps matching clusters. Neither periodicity nor vertex transitivity is assumed. The rotation at a site is required to preserve only its closed cluster.

## Organization of the argument

Suppose one such rotation exists. Pointed congruence transports it to every center. Choose frames by mapping each cluster to the same marked reference cluster. This also matches the selected axes even if a cluster has several. Lemma A1 gives a common positive shortest off-axis distance, which we scale to one. Call a segment between distinct sites **short** if its length is strictly below one. A short edge lies on the selected axis at both endpoints. Its direction therefore determines the axis at each end.

The following alternatives are exhaustive. With no short edges, A6 forces every unit ring to have side length one. Chapter B then rules out the resulting icosahedra. If some site has short neighbors on opposite rays, all sites do, and C1 rules out that arrangement. In the remaining case there is just one short neighbor at each site. Indeed, if two were on the same ray, the nearer of them would have short neighbors in both directions. The short edges thus form disjoint pairs, called dimers. In this case D2 establishes visibility of the sides, E4 gives reciprocity, and F3 bounds the heights of unit neighbors. G2 excludes height zero. G3–G5 then use the positive-height argument of Chapter C, and B5 completes the exclusion.

All inequalities involving decimals use exact rational endpoints. Angles written in degrees abbreviate multiples of $\pi/180$. Symbols for distances and coordinate axes are local to each chapter. The same letters may denote different geometric quantities after a change of coordinates.
