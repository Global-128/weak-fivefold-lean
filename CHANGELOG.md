# Publication history

## 0.2.0 · 6 December 2026

- Added a research-status notice and a public corrections link to the
  manuscript. Expanded the discussion of related work and distinguished
  the preprint and journal versions of the regularity-radius result.
- Documented [differences between proof routes](DEVIATIONS.md) and preserved
  the numbering of the 38 manuscript items.
- Added [project citation](CITATION.cff), [BibTeX](CITATION.bib),
  [formalization metadata](formalization.yaml) and a [rights notice](RIGHTS.md).
- Separated the public axiom audit from the sandbox preflight and added an
  application-specific Ubuntu user namespace rule when required.
- Checked the four fivefold generators, angle, fixed axis and exact off-axis
  period in a [separate Lean file](docs/RotationCheck.lean) importing only the
  frozen statement and Mathlib.
- Added a [nanoda check](docs/NANODA.md) of the main theorem alongside
  the existing full verification. Added checks for the metadata and the
  distributed manuscript.
- Retained all 77 files in the original proof input manifest without changes.
  The release number identifies the research artifact. The Lake package
  version remains at 0.1.0 to preserve the verified build inputs.

## Initial public snapshot · 6 December 2026

[Commit e943a46](https://github.com/Global-128/weak-fivefold-lean/tree/e943a4611ee1e547d742775ac86a2a30928d48bf)
preserves the original 28-page public manuscript and the local verification
receipts. Its documents described the state before upload. The
[first hosted run](https://github.com/Global-128/weak-fivefold-lean/actions/runs/47553896584)
built the library but failed while creating a sandbox. Both control cases
returned 1 with a UID mapping permission error. The main comparison was skipped.

For the earlier mathematical arguments, see the [archived manuscript](history/README.md).
Corrections should reference the affected edition. A material mathematical
correction warrants a new version and a description of the affected claims.
