# Local fivefold symmetry in three-dimensional Delone sets

**Public research draft 0.2.0 · 6 December 2026**

[![Formal verification on main](https://github.com/Global-128/weak-fivefold-lean/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Global-128/weak-fivefold-lean/actions/workflows/verify.yml?query=branch%3Amain)

AI assistants developed the argument, wrote the manuscript and formalized the proof.
Independent human review of the mathematics and the translation into Lean is pending.
[Provenance](CONTRIBUTIONS.md) · [Corrections and questions](https://github.com/Global-128/weak-fivefold-lean/issues) · [Edition history](CHANGELOG.md)

For a Delone set in Euclidean three-space, let R be its exact covering radius. Suppose all closed clusters of radius 2R are congruent by ambient isometries taking their centers to one another. The theorem excludes a fivefold rotation fixing the center of any such cluster. This is the statement of [Dolbilin’s Conjecture 3](https://arxiv.org/pdf/2011.00558#page=4).

[English paper (PDF)](paper/weak-fivefold.pdf) · [Offline HTML](paper/weak-fivefold.html) · [Markdown](paper/weak-fivefold.md) · [Verification report](verification/REPORT.md)

## Formal result

[Challenge.lean](Challenge.lean) fixes the statement. The following is the entire proof in [Solution.lean](Solution.lean) after importing the geometric library.

```lean
theorem Fivefold.weak_fivefold : Fivefold.WeakFivefold :=
  Fivefold.no_short_equivalence.mpr Fivefold.Model.no_short
```

A hypothetical bad point yields one marked model and a positive least off-axis distance. Shorter edges can occur only along the selected axes. The geometry of the three exhaustive cases is proved in 59 library modules.

| Case | Exclusion | Main obstruction |
|---|---|---|
| No short edges | [Model.no_short](WeakFivefold/NoShort.lean) | Five exterior centers violate the simultaneous radius and separation bounds. |
| Short edges on both rays | [Model.no_both_rays](WeakFivefold/BothRays.lean) | A least-height pentagon contradicts the local projection and cycle constraints. |
| Isolated pairs | [Model.no_dimer](WeakFivefold/NoDimer.lean) | Reciprocity and a finite midpoint estimate force unit-sided rings, which are incompatible with a short partner. |

The recorded local Linux build and sandboxed full verification both returned 0. The [axiom inventory](verification/certified-full/axioms.log) covers 613 public theorems and lemmas including the main result. Its dependencies are confined to `propext`, `Classical.choice` and `Quot.sound`. The [expanded statement](docs/ExpandedTarget.lean) also accepts the theorem directly. The [reference](Reference.lean) uses the same geometric library with a separate case analysis.

A [second kernel check](docs/NANODA.md) of the same exported theorem was accepted by
[nanoda and Lean](verification/certified-nanoda/result.json). Both kernels depend on
the chosen statement and the exporter. The two proof assemblies share geometric
lemmas. The [statement audit](docs/STATEMENT.md) identifies what readers should
check against the original conjecture.

The [rotation check](docs/RotationCheck.lean) uses only the challenge and Mathlib.
It verifies the angle, fixed axis, exact period off the axis and equivalence of
the four generators (±72° and ±144°) in centered coordinates.
Its [ten auxiliary results](verification/review/rotation.log) are counted separately.

## Reproduce from the repository root

Use a Linux environment with Git, Python 3.10 or newer, elan and working unprivileged bubblewrap. The toolchain and Mathlib commit are locked.

```sh
python3 scripts/cache.py
lake build
lake env lean docs/ExpandedTarget.lean
python3 scripts/check_rotation.py --log verification/repro-rotation.log
python3 docs/check_proof_dag.py
python3 docs/check_map.py
python3 scripts/check_bounds.py
python3 scripts/test_verifier.py
python3 scripts/check_sandbox.py --out verification/repro-controls
lake comparator --config=comparator-reduction.json
lake comparator --config=comparator-column.json
python3 scripts/verify.py --full --out verification/reproduction
python3 scripts/check_nanoda.py --out verification/repro-nanoda
```

See the [verification guide](docs/VERIFICATION.md) for controls, WSL commands, expected logs and trust assumptions. The [workflow](.github/workflows/verify.yml) checks the inventory before the sandbox controls and requires both the full comparison and the nanoda run. Consult the [hosted checks](https://github.com/Global-128/weak-fivefold-lean/actions/workflows/verify.yml) for the exact commit of interest. The [initial hosted failure](CHANGELOG.md) and local results are recorded separately.

## Reading guide

- [Definition and quantifier audit](docs/STATEMENT.md) and [mathematical review](docs/AUDIT.md)
- [Proof dependencies](docs/ROADMAP.md), [machine-readable graph](docs/proof-dag.json) and [theorem map](docs/THEOREM_MAP.md)
- [Contributions, AI use and review status](CONTRIBUTIONS.md)
- [Manuscript build instructions](paper/tools/README.md) and [earlier draft and change record](history/README.md)

The 29-page manuscript follows the implemented proof. All 38 numbered items have entries in the [theorem map](docs/THEOREM_MAP.md). The map checker resolved 247 distinct Lean names and found every one in the project dependencies of `Fivefold.weak_fivefold`. This check complements the mathematical review of how each argument is stated.

A4 uses the sum of the two incident directions. C2 proves a covering bound by moving toward a target on the supporting line. F1–F3 use two finite compositions of isometries to control the partner gap. G2 treats the equatorial case separately. The superseded angular classification, full gap enumeration and global group argument are preserved only in the historical manuscript. See the [detailed proof comparison](DEVIATIONS.md) for the changes and their downstream uses. No priority or peer-review claim is made.

## Cite and review this edition

*Local fivefold symmetry in three-dimensional Delone sets*, weak-fivefold-lean project,
public research draft 0.2.0 (6 December 2026). [Versioned deposit](https://github.com/Global-128/weak-fivefold-lean/tree/v0.2.0) · [BibTeX](CITATION.bib) · [Citation File Format](CITATION.cff) · [Formalization metadata](formalization.yaml).

The project name identifies the deposit. No individual mathematical author has been
designated. This edition grants no new license. See [reuse and attribution](RIGHTS.md).
For corrections, please identify the edition, the relevant page or declaration and any
supporting reference in a [review issue](https://github.com/Global-128/weak-fivefold-lean/issues/new?template=review.md).
