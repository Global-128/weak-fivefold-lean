# Verification report · Revised manuscript · 6 December 2026

**The full Linux verification returned 0 for `Fivefold.weak_fivefold : Fivefold.WeakFivefold`.** The [machine report](certified-full/result.json), [exit codes](certified/exits.json) and [Comparator transcript](certified-full/comparator.log) record this run. The theorem has no additional geometric premises. The stated problem is [Dolbilin’s Conjecture 3](https://arxiv.org/pdf/2011.00558#page=4). See the [correspondence audit](../docs/STATEMENT.md) for the interpretation of fivefold rotation.

## What changed

The revised paper follows the existing Lean proof. The proof files and locks match the preceding release byte for byte. The new edition includes a regenerated graph, a declaration traversal, an updated numerical checker and a separate archive of the earlier text. A fresh WSL 2 checkout under `/home/verifier/submission` was used to rerun the default build and the full sandboxed checks. Windows also built the same proof and ran the axiom audit.

## Recorded runs

| Check | Exit | Evidence |
|---|---:|---|
| Linux default build, 5,153 Lake jobs | 0 | [Clean build](certified/default.log) |
| Full verifier including the main Comparator check | 0 | [Commands](certified/strict.log) · [Result](certified-full/result.json) · [Kernel transcript](certified-full/comparator.log) |
| Public axiom inventory and the reference proof | 0 | [613 queries](certified-full/axioms.log) · [Reference](certified-full/reference.log) |
| Reduction and two-ray Comparator checks | 0 each | [Three cases](certified/reduction.log) · [Two-ray exclusion and reduction](certified/column.log) |
| Frozen-boundary, stale-inventory, extraneous-axiom and missing-report controls | 0 | [Four expected rejections](certified/negative.log) |
| Sandbox control driver | 0 | [Driver](certified/sandbox.log) · [Correct proof exited 0](controls/Correct.log) · [Changed conclusion exited 1](controls/Changed.log) |
| Expanded Euclidean statement | 0 | [Checked example](../docs/ExpandedTarget.lean) · [Output](review/expanded.log) |
| Manuscript and graph, dependency traversal, rational estimates | 0 each | [41 nodes, 113 edges, 38 manuscript IDs](review/dag.log) · [247 names, all reachable](review/map.log) · [102 strict comparisons](review/bounds.log) |
| Windows default build and local verifier | 0 each | [Default build](win-final/default.log) · [Build](win-final/build.log) · [Inventory](win-final/axioms.log) · [Result without Comparator](win-final/result.json) |
| Linux input hashes and Windows comparison | 0 | [Additional exit codes](review/exits.json) · [Linux input check](review/inputs.log) · [Cross-platform check](review/cross-platform.log) |

The final line for the submission in the axiom report is

```text
'Fivefold.weak_fivefold' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The three case exclusions individually have the same axiom list. No axiom outside the allowlist occurred in the inventory. No proof placeholder or new axiom declaration was found in the shipped Lean files. The default Linux log contains 90 module-import warnings and two unused simplification arguments in `Hub.lean`.

## Environment and checksums

The [setup log](certified/setup.log) records Ubuntu 24.04.5 on WSL 2, bubblewrap 0.9.0, Lean 4.36.0 and the nine clean dependency checkouts. The build began with no project build tree. The official Mathlib cache supplied [2,504 cached files](certified/cache.log). A complete source bootstrap of Lean and Mathlib was outside this run. Mathlib is locked to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

The [77 SHA-256 entries](certified/sources.sha256) cover the 66 root and library Lean files, five project scripts, three Comparator configurations, the toolchain, Lake manifest and package file. The separate expanded example was checked after the main run. Windows and Linux axiom output agreed after newline normalization. The frozen challenge has LF-normalized SHA-256 `6ef450dba8ad01f6f776b688c9c086b2b4b3786bfe7da418514a899dd4415b8a`.

## Scope and outstanding work

The formal theorem is complete. The two Comparator modules share the geometric library and assemble the proof differently. The comparison and expanded example establish agreement of the formal target with the retained specification. Readers still need to assess the interpretation of the original mathematical language. No separate abstract rotation-group equivalence is claimed.

The [map](../docs/THEOREM_MAP.md) covers all 38 numbered assertions in this edition. Of the 922 names visited in the public Fivefold namespace, the map cites 247 distinct declarations. These include definitions and intermediate results. The number of mapped names is independent of the number of theorem queries. The 38 rows express a reviewed correspondence, with no claim that Lean parses the prose or that each row is a separate named theorem.

The [revised manuscript](../paper/weak-fivefold.pdf) uses the conditional vector-sum estimate in A4, strict line covering in C2, and finite midpoint inequalities in F1–F3. The dimer equator in G2 uses F3 at zero. The older arguments remain available in the [earlier edition](../history/README.md). This run establishes no separate certification of those earlier arguments.

The PDF was rendered with 28 pages and 55 bookmarks. All pages were inspected after rendering, and [the text checks](review/pdf.log) covered all 38 numbered headings, page dates and word bounds.

Independent human mathematical review, historical priority assessment, authorship and licensing decisions, a hosted GitHub Actions run and publication are outstanding. No repository was pushed. The [reproduction guide](../docs/VERIFICATION.md) gives the commands and trust assumptions. The run directories linked above identify the delivered revision. Older local runs, if present in a working copy, describe earlier snapshots.
