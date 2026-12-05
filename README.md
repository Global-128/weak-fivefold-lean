# Local fivefold symmetry in three-dimensional Delone sets

**6 December 2026 · Revised manuscript following the Lean proof**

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

The clean Linux build and sandboxed full verification both returned 0. The [axiom inventory](verification/certified-full/axioms.log) covers 613 public theorems and lemmas including the main result. Its dependencies are confined to `propext`, `Classical.choice` and `Quot.sound`. The [expanded statement](docs/ExpandedTarget.lean) also accepts the theorem directly. The [reference](Reference.lean) uses the same geometric library with a separate case analysis.

## Reproduce from the repository root

Use a Linux environment with Git, Python 3.10 or newer, elan and working unprivileged bubblewrap. The toolchain and Mathlib commit are locked.

```sh
python3 scripts/cache.py
lake build
lake env lean docs/ExpandedTarget.lean
python3 docs/check_proof_dag.py
python3 docs/check_map.py
python3 scripts/check_bounds.py
python3 scripts/verify.py --full --out verification/reproduction
```

See the [verification guide](docs/VERIFICATION.md) for controls, WSL commands, expected logs and trust assumptions. The [GitHub Actions workflow](.github/workflows/verify.yml) requires the full check. The hosted workflow has not been run.

## Reading guide

- [Definition and quantifier audit](docs/STATEMENT.md) and [mathematical review](docs/AUDIT.md)
- [Proof dependencies](docs/ROADMAP.md), [machine-readable graph](docs/proof-dag.json) and [theorem map](docs/THEOREM_MAP.md)
- [Contributions, AI use and review status](CONTRIBUTIONS.md)
- [Manuscript build instructions](paper/tools/README.md) and [earlier draft and change record](history/README.md)

The 28-page manuscript follows the implemented proof. All 38 numbered items have entries in the [theorem map](docs/THEOREM_MAP.md). The map checker resolved 247 distinct Lean names and found every one in the project dependencies of `Fivefold.weak_fivefold`. This check complements the mathematical review of how each argument is stated.

A4 uses the sum of the two incident directions. C2 proves a covering bound by moving toward a target on the supporting line. F1–F3 use two finite compositions of isometries to control the partner gap. G2 treats the equatorial case separately. The superseded angular classification, full gap enumeration and global group argument are preserved only in the historical manuscript. The revision makes no claim of priority, publication or independent peer review.
