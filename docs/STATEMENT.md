# Frozen problem and correspondence

[Challenge.lean](../Challenge.lean) fixes the definitions used by the proof.
Its only imports are from Mathlib. The source is [Dolbilin, *Local Groups in
Delone Sets*, Conjecture 3](https://arxiv.org/pdf/2011.00558#page=4).

The v0.3.0 module migration changed the header and import visibility.
[The verifier](../scripts/verify.py) checks the current file and then
reconstructs the v0.2.0 text by removing the module header, the
`public` import modifiers and the exposed section declaration. It requires
the reconstructed text to match the previous digest. The geometric
definitions and quantified proposition are unchanged.

| LF-normalized input | SHA-256 |
|---|---|
| [v0.2.0 definitions](https://github.com/Global-128/weak-fivefold-lean/blob/v0.2.0/Challenge.lean) | `6ef450dba8ad01f6f776b688c9c086b2b4b3786bfe7da418514a899dd4415b8a` |
| [v0.3.0 definitions](../Challenge.lean) | `aa83c87b6c62b537761be8e3793903a10e0e8b728703362f4e1be12edecfd2e2` |
| [v0.3.0 judge module](../PalomarChallenge.lean) | `16c06c9a994cb1f29a675a7ab024af25d8a8cc30b95f04827f399ae7ce7501f4` |

## Quantifiers and boundaries

```lean
def WeakFivefold : Prop :=
  ∀ X : Set E, Delone X → PointedCongruent X (coveringRadius X) →
    ∀ x ∈ X, ¬ HasFivefold X (coveringRadius X) x
```

| Mathematical object | Lean encoding | Boundary and scope |
|---|---|---|
| Three-dimensional Euclidean space | `E := EuclideanSpace ℝ (Fin 3)` | The distance is the Euclidean 2-norm distance. The three coordinates are labeled 0, 1 and 2. |
| Uniform discreteness | `Separated X` | One strictly positive real gap works for every pair of distinct points, and equality at the gap is allowed. |
| Relative density | `RelativelyDense X` | One finite positive real radius covers every ambient point by a closed ball with center in X. This excludes the empty set. |
| Delone | `Delone X` | Conjunction of the previous two predicates. No periodicity, finite local complexity, group transitivity, or density normalization. |
| Distance to the set | `nearestDistance X p` | The real infimum of the image of X under distance from p. The theorem `Delone.nearest` proves attainment. |
| Exact covering radius | `coveringRadius X` | Supremum over all ambient points. `Delone.covering_lub` and `Delone.radius_le_iff` establish the least-cover characterization. No farthest point is assumed to exist. |
| Closed cluster | `cluster X R x` | Includes the marked center for x in X and all points at distance exactly 2R. No strict inequality and no omission of axial points. |
| Equivalence of every pair | `PointedCongruent X R` | For each ordered pair in X, the ambient bijective isometry may depend on both centers. The equality is an equality of sets, and the marked center is preserved. Reflections are allowed here. |
| Rotation | `cos72`, `sin72`, `turn` | The cosine is (√5−1)/4 and the sine is the positive square root of its squared complement. The 2-by-2 rotation block fixes the third coordinate. `turn_isometry`, `turn_iterate_five`, `turn_orbit_injective` and `axial_of_turn_fixed` verify the metric and orbit properties. |
| Existence of a fivefold axis | `HasFivefold X R x` | There is an arbitrary ambient isometric frame sending x to zero. In this frame the whole marked cluster is invariant under the rotation. Conjugating back gives a rotation about the inverse image of the third axis. The frame need not preserve orientation. |
| Conclusion | `∀ x ∈ X, ¬ HasFivefold … x` | Excludes even one axis at even one site. Does not assume that nontrivial axes are unique. |

Every physical line through x can be sent to the third axis by translating the center and choosing an orthonormal basis. Conversely, Euclidean isometries are affine, so the inverse image of this axis is a line. Orientation reversal can change the rotation to its inverse, which has the same invariant sets. A rotation of order five by twice the angle generates the same five-element subgroup. These observations explain the choice of a coordinate definition. The equivalence to a separate abstract rotation-group API has not been mechanized.

## A separate check of the rotation matrix

[RotationCheck.lean](RotationCheck.lean) imports the frozen challenge and Mathlib alone.
It identifies the algebraic coefficients with the cosine and sine of 2π/5,
proves that the fixed points are exactly the third axis, and gives minimal period
five for every off-axis point. For each of the four angles ±72° and ±144°,
`generators_iff` proves that `HasFivefold` is equivalent to invariance of the
original cluster under the corresponding rotation conjugated by a centered frame.
[All ten auxiliary axiom queries](../verification/v0.3.0/rotation.log) use only
the three permitted axioms. These are checks of the coordinate formulation. The geometric
interpretation of an arbitrary ambient frame still warrants human review.

Run `lake env lean docs/RotationCheck.lean` from the project root, or use
[the driver](../scripts/check_rotation.py) to check the axiom output as well.
The ten results are audited separately from the 613 library and solution queries.
The main theorem assumes none of them.

## Reduction without changing the target

`weakFivefold_iff_no_model` proves that the exact target is equivalent to emptiness of the common-frame model. One direction takes a counterexample and constructs the model, including a nearest off-axis witness. The other recovers a Delone set, congruence, and a bad point from a model. The original positive length d remains explicit. A calculation after rescaling in the manuscript cannot silently be treated as an identity at arbitrary d.

`branch_equivalence` proves equivalence with all three universal exclusions. The lemmas `Model.no_short`, `Model.no_both_rays` and `Model.no_dimer` discharge the three alternatives. The equivalences `two_case_equivalence` and `no_short_equivalence` successively remove the latter two cases.

## Acceptance criterion

[Solution.lean](../Solution.lean) proves
`Fivefold.weak_fivefold : Fivefold.WeakFivefold`. The full verifier checks the
same name in three separate environments.

- **Statement.** [PalomarChallenge.lean](../PalomarChallenge.lean) duplicates
  the frozen definitions and appends the expected theorem with one deliberate
  `sorry`. The verifier checks its exact text against the definitions and a
  fixed suffix. This module imports only Mathlib and is isolated from the
  solution. Its placeholder has no evidentiary value as a proof.
- **Proof.** [The primary Comparator configuration](../comparator.json)
  checks the solution against that independent statement with only
  `propext`, `Classical.choice` and `Quot.sound` permitted. The solution
  must have a complete proof free of `sorryAx`.
- **Second assembly.** [Reference.lean](../Reference.lean) constructs a
  model directly from a bad point and uses the trichotomy. The
  [reference comparison](../comparator-reference.json) checks agreement
  between this proof and the solution. Both use the same geometric lemmas.

The two comparisons test formal agreement. Assessing whether the definitions
capture the original conjecture remains a task for readers.

## Revision boundary

The revised manuscript changes intermediate arguments while leaving every quantified predicate in [Challenge.lean](../Challenge.lean) unchanged. The [expanded example](ExpandedTarget.lean) directly assigns the submitted proof to the statement with Euclidean space, the supremum and infimum, the rotation and the closed-cluster predicate spelled out. The separate [dependency traversal](Dependencies.lean) reads the imported environment after proof compilation.
