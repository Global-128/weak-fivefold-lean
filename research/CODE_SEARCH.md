# Search for public proofs and formalizations

On 6 December 2026 (Beijing), we queried GitHub's REST search endpoints for code (20 queries), repositories (7), issues including pull requests (3), and commits (3). The [query record](code-search.json) gives the literal queries, reported counts, incomplete-result flags and matched repositories. It also records ten queries of the [Palomar results index](https://data.palomar-registry.org/api/v1/results?q=Delone). All GitHub result sets fit on one page of 100 hits. Repeated hits across searches are possible. We screened the results for close candidates and read relevant sources selectively. This was a text search, with no exhaustive proof-term or semantic comparison.

## What we found

| Lead | Assessment |
|---|---|
| [DeepMind conjectures](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Geometry/Discrete/Delone/Conjectures.lean) and [local regularity](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Geometry/Discrete/Delone/LocalRegularity.lean) | Closest Lean hit. These files cover growth of the regularity radius with dimension, cluster group order bounds, low-dimensional examples and criteria for regularity. We found no proof excluding an individual order-five axis at 2R in three dimensions. |
| [Pentagonal inequality](https://github.com/google-deepmind/formal-papers-2018/blob/ae7ebeb67678b5c7dc175d72c20a034a5deb5a51/arxiv/1810.12808/Papers/arxiv_1810_12808/AppendixRefutations.lean) | The Lean hit for “5-gonal” concerns a metric inequality. The Dolbilin hits in [Atlas](https://github.com/facebookresearch/atlas-lean) concern Ising homology. |
| [Voronoi neighborhoods](https://github.com/BorisTheBrave/lean-voronoi-nbhd) and [inflation-symmetric model sets](https://github.com/stalex444/pdt-inflation-model-set-dimension) | Among eight README matches for Delone in Lean repositories. Covering estimates and cut-and-project dimensions address different questions. |
| [OpenAI contents](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/CONTENTS.md), [metadata](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/formalization.yaml) and [Anthropic catalog](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/README.md) | No matches in these catalogs for Delone, Dolbilin, 5-gonal, fivefold symmetry or 2R-clusters (case-insensitive). Individual PDFs were outside this catalog check. |
| GitHub commits and READMEs | The “weak fivefold” commit hit identifies this project's own [initial snapshot](https://github.com/Global-128/weak-fivefold-lean/commit/e943a4611ee1e547d742775ac86a2a30928d48bf). Our own work is excluded as competing evidence. A [polyhedral computation commit](https://github.com/MathieuDutSik/polyhedral_common/commit/8bd12aa99f646c93fcfb040458411c14f1774f78) returned for Dolbilin and Delone did not present this proof. |

At Palomar revision 2037 (2,123 results in 1,605 projects), the name Dolbilin, Shtogrin, fivefold, 5-gonal and the arXiv number returned no entries. The Delone hit, PALOMAR-2026-10-22-000030, is about inflation-symmetric model sets. PALOMAR-2026-10-15-000017 concerns orders in the integer general linear group. A local rotation need not give such a lattice automorphism. The regularity-radius query found a random-walk result. We saw no matching theorem among the broader 5-fold hits. A Fermat query served as a positive control.

## How to repeat the searches

Run these examples in a shell with authenticated GitHub CLI access. Use each category and query string in the JSON for a full rerun. Registry queries use the `q` parameter. The indexes change over time.

```sh
gh api -X GET search/code -f q='"Dolbilin" language:Lean' -F per_page=100
curl -fsSG https://data.palomar-registry.org/api/v1/results --data-urlencode 'q=Delone'
```

In particular, the exact Lean identifier `WeakFivefold` returned zero GitHub code hits even though the initial repository snapshot already contained it. The repository and commit queries did find this project. This illustrates the limits of treating an empty search as evidence. See the [overall assessment](../PRIORITY.md) and [literature review](LITERATURE_REVIEW.md).
