# Priority investigation

**Finding on 6 December 2026, Beijing time.** We found no earlier public proof of the same result in the sources searched. We also found no earlier formalization of a proof of this result there. The project does not claim worldwide priority. Both findings are provisional and depend on the search coverage and the accuracy of the statement comparison.

## Which result counts?

The question is [Dolbilin's Conjecture 3, p. 4](https://arxiv.org/pdf/2011.00558#page=4). For a Delone set in Euclidean three-space, take the exact covering radius R. If all pointed closed 2R-clusters are mutually congruent, can **any one** of those clusters admit a rotation of order five about an axis through its center? This project proves exclusion. We sought proofs of that implication and stronger results that would imply it, including proofs with different names or normalizations. See the [quantifier audit](docs/STATEMENT.md).

- [Dolbilin et al., Theorem 4.4](https://arxiv.org/pdf/1909.05805#page=13) exclude icosahedral symmetry. Excluding that group leaves smaller subgroups containing a single fivefold axis to consider.
- [Dolbilin's 2024 survey, §7](https://www.mathnet.ru/eng/tm4397) restates the target as Conjecture 7.1. Theorem 7.6 uses congruence at 4R and excludes fivefold symmetry at 4R. The hypothesis at 2R need not supply congruence at 4R. A rotation of a smaller cluster need not preserve the additional points of a larger cluster.
- The crystallographic restriction for a lattice or a globally regular system does not establish this local implication. The assumption gives an isometry between each pair of clusters without requiring it to preserve the entire set.

See the [literature comparison](research/LITERATURE_REVIEW.md), [bibliographic search log](research/literature-search.md), [GitHub and Palomar investigation](research/CODE_SEARCH.md) and [machine-readable queries](research/code-search.json). The records distinguish a public argument, a formal proof, and a dated release with successful verification.

## Evidence for this project

| UTC on 5 December 2026 | Beijing on 6 December | Public record |
|---|---|---|
| 18:28:15 | 02:28:15 | The [push workflow](https://github.com/Global-128/weak-fivefold-lean/actions/runs/47553896584) identifies [e943a46](https://github.com/Global-128/weak-fivefold-lean/tree/e943a4611ee1e547d742775ac86a2a30928d48bf), including the paper and Lean proof. The hosted sandbox step failed. |
| 19:03:24 | 03:03:24 | [Release v0.2.0](https://github.com/Global-128/weak-fivefold-lean/releases/tag/v0.2.0) records the paper and the [successful two-kernel workflow](https://github.com/Global-128/weak-fivefold-lean/actions/runs/47556408037) at f54326c. |

The first time is the creation time of a GitHub Actions run. The second is the publication time of a GitHub release. These records identify snapshots and events. They do not date discovery, establish when every file first became publicly visible or exclude earlier work elsewhere. The move to the module system in 0.3.0 preserves the proposition.

## Limits and corrections

The search covered accessible literature and public code using multiple spellings, citations and related statements. There are limits from indexing lag, access restrictions, translation, mathematical equivalence and unpublished work. A proof in another prover or under an unfamiliar name might escape the queries. Independent mathematical review is still open. Please [report competing evidence](https://github.com/Global-128/weak-fivefold-lean/issues) with the earliest accessible version, exact location and an explanation of how it implies the 2R result. Credit and dates should be revised if the evidence changes.
