# Search record for mathematical priority

The literature search took place on **6 December 2026 in Beijing**. The [assessment](LITERATURE_REVIEW.md) gives the mathematical comparison and source locations. The reference snapshot is [commit e943a46](https://github.com/Global-128/weak-fivefold-lean/tree/e943a4611ee1e547d742775ac86a2a30928d48bf). Its [GitHub push workflow](https://github.com/Global-128/weak-fivefold-lean/actions/runs/47553896584) was created on 5 December 2026 at 18:28:15 UTC, already 6 December in Beijing. This event documents a repository snapshot. It cannot date the discovery, establish continuous public availability or rule out earlier work by others.

## Screening rule

The search targeted a prior public proof or disproof of [Dolbilin's Conjecture 3](https://arxiv.org/pdf/2011.00558#page=4), including stronger assertions that would imply it. A candidate had to address three-dimensional Delone sets, pointed closed clusters at twice the covering radius, and a local rotation of order five. Stronger assertions could drop congruence or show that at least one site must lack such a rotation. The search also included the two related kernel and density conjectures, restrictions on possible local groups, solutions under other names, and possible examples contradicting the claim.

The procedure used title and metadata filtering, followed by abstract screening and targeted reading of relevant theorem statements and proofs where accessible. It included backward references from the main papers and forward citations from the works below. Searches of the open web were ranked and selective. No search counts below measure the number of papers read in full. Counts overlap across queries, preprints, translations and editions. They are observations from this search session and may change when rerun.

## Reproducible database queries

### arXiv

The [arXiv API](https://export.arxiv.org/api/query) was queried with `sortBy=submittedDate` and `sortOrder=descending`. Each query returned its reported total. For the first query, the title screen retained titles containing *Delone* or *cluster*.

| `search_query` | `max_results` | Returned |
|---|---:|---:|
| `(ti:Delone OR ti:Delaunay) AND (ti:sets OR ti:cluster OR ti:axis OR ti:groups)` | 300 | 71 |
| `(abs:Delone OR abs:Delaunay) AND (abs:"local groups" OR abs:"regularity radius" OR abs:"fivefold" OR abs:"five-fold" OR abs:"2R-clusters")` | 150 | 6 |
| `(au:Dolbilin OR au:Shtogrin OR au:Stogrin OR au:Dolbiline) AND cat:math.*` | 150 | 19 |

Relevant records included [2011.00558](https://arxiv.org/abs/2011.00558), [1909.05805](https://arxiv.org/abs/1909.05805) and [2306.11127](https://arxiv.org/abs/2306.11127). The title screen also returned 2026 papers on [covariant kernels](https://arxiv.org/abs/2610.12770), [bi-Lipschitz equivalence](https://arxiv.org/abs/2609.01763) and [self-similarity](https://arxiv.org/abs/2608.11867). Their titles gave no indication that they settled the local rotation question.

### zbMATH Open

The [zbMATH Open API](https://api.zbmath.org/v1/document/_search) returned the following totals for `search_string`. The title screen used records with a publication year of 2015 or later. Some entries had restricted metadata, including Zbl 1475.11138.

| Query | Returned |
|---|---:|
| `ti:delone sets` | 79 |
| `ti:local groups & au:dolbilin` | 4 |
| `au:dolbilin & py:2023-2026` | 5 |
| `au:shtogrin & py:2023-2026` | 2 |
| `ti:regularity radius` | 20 |

Useful records included Zbl 1540.52025, 1490.52013, 1543.52028, 1500.52009, 1569.52034, 1512.52025, 1477.52023 and 1568.52012. The [2024 survey](https://zbmath.org/1569.52034) was particularly useful for locating related work.

### Crossref and OpenAlex

The [Crossref works API](https://api.crossref.org/works) was queried with `rows=100`, `select=title,DOI` and `filter=from-pub-date:2020-01-01,until-pub-date:2026-12-06`. Each of the following `query.title` strings returned a first page of 100 ranked matches. The Russian request succeeded on retry.

```text
local groups Delone sets
regularity radius of Delone sets
локальные группы множеств Делоне
fifth order axes in isometric Delone sets
crystalline kernel conjecture Delone sets
```

The title filter retained *Delone* and *Делоне*. The final three searches also screened for *пятого порядка*, *regularity radius* and *Delaunay set*. Only the first page of each query was used.

The [OpenAlex works API](https://api.openalex.org/works) used `filter=from_publication_date:2020-01-01,to_publication_date:2026-12-06`, `per_page=100`, `select=display_name,publication_year,doi` and the following `search` strings. Titles were screened for terms relating to Delone sets, crystallography, regular systems and fivefold symmetry.

| Search | Returned |
|---|---:|
| `"Delone sets" "local groups"` | 8 |
| `"Delone" "2R-isometric"` | 1 |
| `"Delone" "regularity radius"` | 10 |
| `"Dolbilin" "fivefold"` | 4 |
| `"множества Делоне" "пятого порядка"` | 1 |

## Forward citation checks

The linked OpenAlex queries use the canonical work ID returned by the API, `filter=cites:WORK_ID`, `per_page=100` and no date filter. Each link retrieves the live citation list. The preprint and chapter resolved to one work ID, as did the two editions of the survey. Translations of other publications may remain separate. Counts of zero give little information about recent publications.

| Seed | OpenAlex search | Citing records |
|---|---|---:|
| [Local Groups in Delone Sets](https://doi.org/10.1007/978-3-030-76798-3_1) | [W3097970404](https://api.openalex.org/works?filter=cites:W3097970404&per_page=100&select=id,display_name,doi,publication_year) | 7 |
| [On the Regularity Radius of Delone Sets in three dimensions](https://doi.org/10.1007/s00454-021-00292-6) | [W2972587005](https://api.openalex.org/works?filter=cites:W2972587005&per_page=100&select=id,display_name,doi,publication_year) | 17 |
| [Local groups in Delone sets in the Euclidean space](https://doi.org/10.1107/S2053273322007549) | [W4293561733](https://api.openalex.org/works?filter=cites:W4293561733&per_page=100&select=id,display_name,doi,publication_year) | 1 |
| [Local Theory of Regular Systems and Delone Sets](https://doi.org/10.4213/tm4397) | [W4402375340](https://api.openalex.org/works?filter=cites:W4402375340&per_page=100&select=id,display_name,doi,publication_year) | 0 |
| [On a convex polyhedron in a regular point system](https://doi.org/10.1070/IM9265) | [W4205346508](https://api.openalex.org/works?filter=cites:W4205346508&per_page=100&select=id,display_name,doi,publication_year) | 1 |
| [Local groups in Delone sets, a conjecture and results](https://doi.org/10.1070/RM10037) | [W4205905206](https://api.openalex.org/works?filter=cites:W4205905206&per_page=100&select=id,display_name,doi,publication_year) | 2 |
| [Bounds for the Regularity Radius of Delone Sets](https://doi.org/10.1007/s00454-024-00666-6) | [W4399923592](https://api.openalex.org/works?filter=cites:W4399923592&per_page=100&select=id,display_name,doi,publication_year) | 1 |
| [Delone Sets and Tilings, Local Approach](https://doi.org/10.1134/S0081543822040071) | [W4312774486](https://api.openalex.org/works?filter=cites:W4312774486&per_page=100&select=id,display_name,doi,publication_year) | 2 |
| [Delone sets with 2R-regularity conditions](https://doi.org/10.1134/S0081543818060081) | [W2908025191](https://api.openalex.org/works?filter=cites:W2908025191&per_page=100&select=id,display_name,doi,publication_year) | 13 |
| [Delone sets, local rules, countable families and periodicity](https://doi.org/10.1134/S199508022560551X) | [W4412403247](https://api.openalex.org/works?filter=cites:W4412403247&per_page=100&select=id,display_name,doi,publication_year) | 0 |
| [Regularity conditions in three dimensions](https://doi.org/10.1007/s10958-020-04909-8) | [W3038707289](https://api.openalex.org/works?filter=cites:W3038707289&per_page=100&select=id,display_name,doi,publication_year) | 0 |

A second check used the [Semantic Scholar Graph API](https://api.semanticscholar.org/graph/v1/paper/DOI:10.1007/978-3-030-76798-3_1?fields=citations.title,citations.year). The DOI lookups returned three citations for the chapter, zero for the English survey and one for the 2022 IUCr article. A separate request for `ARXIV:2011.00558` returned HTTP 429. AnySearch citation lookups returned ten records for the 2021 regularity-radius article and one for the 2022 IUCr article, with a limit of ten. Its paper searches for `Delone sets regularity radius` and `Local groups Delone sets` returned some records outside the requested year or author filters, so these served only as discovery leads.

## Author lists, preprint repositories and indexed web

The search also consulted [Steklov publication list for N. P. Dolbilin](https://www.mi-ras.ru/index.php?c=pubs&id=8890&l=1&showall=show&showmode=years), [list for M. I. Shtogrin](https://www.mi-ras.ru/index.php?c=pubs&id=8893&l=1&showall=show&showmode=years), Math-Net.Ru article pages and journal references. The Russian title of the manuscript mentioned in footnote 1 of [the survey, p. 144](https://www.mathnet.ru/php/getFT.phtml?jrnid=tm&option_lang=eng&paperid=4397&what=fullt#page=16) prompted searches for the $4R$ result and potential extensions.

The [Hexagon catalog](https://hexagonmath.org/search?q=fivefold) returned zero works for each of `Dolbilin`, `Delone`, `5-gonal`, `Delaunay sets`, `crystalline kernel`, `pentagonal symmetry`, `2R-isometric` and `2R-cluster`. The query `fivefold` returned two unrelated works, 2611.01242 on celestial mechanics and 2609.00147 on algebraic geometry.

The following are representative queries as entered. Site restrictions record targeted web searches. They do not imply a complete search of any site.

<details>
<summary>English and author-name variants</summary>

```text
"Weak 5-gonal symmetry conjecture" Delone proof fivefold
"order five" "2R-clusters" Dolbilin conjecture local groups solved
"fivefold" symmetry "Delone sets" clusters congruent 2026 conjecture solved
"Local groups in Delone sets" fivefold 2026 2025 Shchogrin Stogrin Dolbilin "conjecture" crystal kernel
"Delone sets" "local groups" 2025 2026 limit regularity Dolbilin Shtogrin generalised crystallographic restriction site:mathnet.ru
"Delone" 2R-clusters "axis" 2026 conjecture solved site:arxiv.org
"weak 5-gonal" "5-fold axis" "conjecture" Dolbilin crystal kernel 2026
"fifth-order" "4R-isometric" Delone Dolbilin "conjecture" proof
"2R-isometric" "order five" Delone sets 2025 2026 proof "7.1" local symmetries
"fivefold" "2R-isometric" Delone Dolbilin crystallographic restriction regularity radius 2025 2026
"local symmetries of order five" Dolbilin "4R" Delone conjecture solved
"crystal kernel conjecture" Dolbilin axis 5-fold 2026 Delone set solved conjecture
"pentagonal symmetry" "Delone"  "2R" 2026 2025 axis Shtogrin regularity proof
"2R-clusters" Delaunay "order 5" locally regular spider pentagonal Dolbilin Štogrin conjecture 2026
"local 5-fold symmetry" "Delone" "cluster" crystal 2025 2026 Dolbilin "C5"
"2R-isometric" "Dolbilin" clusters symmetry 2025 2026 delone local rotational groups order 5 site:arxiv.org OR site:mathoverflow.net OR site:mathnet.ru OR site:openreview.net
"Dolbilin" "5-gonal" Delone sets MathOverflow AI open proofs 2025 2026 site:mathoverflow.net OR site:aiproofwatch.com OR site:openreview.net
"icosahedral" "regularity radius" "2R" Delone sets symmetry order 5 pentagon example Delone systems 2026 2025
"pentagonal symmetry" "Dolbilin" Delone point sets locally regular regular systems MathSciNet
```

</details>

<details>
<summary>Russian and alternative formulations</summary>

```text
"Делоне" "пятого порядка" "Долбилин" 2R-кластеры гипотеза оси Штогрин
"Делоне" "5-го порядка" "кластеры" Долбилин гипотеза 2025 2026
"пятерной симметрии" "Делоне" 2R-кластеры локальные группы Долбилин
"Локальные группы" "множеств Делоне" 2026 2025 гипотезы Штогрин осей
"Долбилина" "пятого порядка" Делоне правильная система гипотеза изогональная
"Делоне" "локальная теория" "2026" кристаллографическое ограничение осей пятого порядка
"Об оси пятого порядка" "Долбилин" 4R-изометричных
"локальных симметриях пятого порядка" 2R-изометричного множества Делоне 2025 2026
"4R-изометричных" "пятого порядка" Долбилин и Штогрин 2025 2026 вращений
"поворотов пятого порядка" "Делоне" "гипотезы" 2R-изометричные
2026 Delone sets regularity radius Nikolay Dolbilin Garber clustering lower bounds conjecture 2025 2026
"N(2R) = 1" cluster group C5 Delone sets
"fivefold" "Dolbilin" 2026 Delone sets symmetry local rotation axis conjecture
"локальных групп" "Делоне" "Долбилина" пятый 2026 многогранники кластеры теорема
Dolbilin "2R-Regularity Conditions" 2018 "2R" curvature axis clusters rotation local group order 5
"2R-условиями" "правильности" Долбилин пятого порядка 2018 Делоне кластеры
"Delone" "crystalline kernel" conjecture solved 2026 preprint symmetry groups fivefold axis open problem proof
"Delone" site:hexagonmath.org "regularity" radius Dolbilin "local groups"
"2R" "local" "fivefold" "Delone sets" pentagonal discrete geometry 2025 2026 site:mathoverflow.net
"weak fivefold" "Delone" AI earlier proof conjecture formal math Hexagon AI open problems Palomar site:hexagonmath.org
site:mathnet.ru "Долбилин" "2R-изометричных" "локальных групп" ось 2026 2025
```

</details>

<details>
<summary>Exploratory searches in Chinese, German and French</summary>

```text
德洛内集 五重对称 局部群 多尔比林 猜想 2R 簇
Delone Mengen fünfzählige Drehachse kongruente Cluster 2R Dolbilin
ensembles de Delone symétrie pentagonale amas congruents Dolbilin conjecture 2R
```

</details>

<details>
<summary>Literature search interface</summary>

```text
Dolbilin local groups in Delone sets symmetry conjecture 2R clusters order five
local theory regular systems regularity radius Delone sets Sh(t)ogrin pentagonal axis
```

</details>

## Access and evidence limits

- Direct queries to Google Scholar for `"Dolbilin" "fivefold" "Delone sets"` and to MathSciNet for `local groups in Delone sets` returned HTTP 403. No authenticated search of either service was completed.
- The [assessment](LITERATURE_REVIEW.md) identifies theorem-level comparisons separately from abstract-level screening. The 2021 short note was checked through an indexed excerpt including p. 1138. For the 2018 regularity paper, a full-text request failed and only the abstract was assessed. Some other journal records exposed only metadata or abstracts. A short abstract cannot exclude relevant results buried in a proof.
- Citation indexes have delays, duplicate records and gaps. Unindexed manuscripts, recently uploaded work, theses, private correspondence and seminar results may be missing. No author was contacted. This search did not include an independent referee assessment of the project's proof.
- For a new candidate, preserve the earliest public URL or archive record, version date, theorem and proof location. Compare both the hypothesis radius and the symmetry radius before deciding whether the result implies the target. Record any changed conclusion in the [assessment](LITERATURE_REVIEW.md).
