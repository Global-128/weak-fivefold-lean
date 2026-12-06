# Verification report · Public research draft 0.3.1 · 6 December 2026

## Edition 0.3.1

The [current input manifest](v0.3.1/sources.sha256) differs from the prior edition in
the Lake package version and the publication metadata checker only. The 70 Lean files,
five Comparator configurations, dependency lock and toolchain are unchanged.
The [PDF inspection](review/pdf-0.3.1.log) covers the revised attribution, 29 pages,
56 bookmarks, 38 numbered items and 14 external targets. The archived 0.3.0
results below describe that run. For the new runs and original artifacts, see the
[0.3.1 release](https://github.com/Global-128/weak-fivefold-lean/releases/tag/v0.3.1)
and check the commit in each report.

## Local Linux execution for 0.3.0

We used a fresh project build directory under WSL 2 with pinned dependencies and a populated dependency cache. We compiled the project from source. The [89-file manifest](v0.3.0/sources.sha256) includes the proof and question modules, auditing code, Comparator configurations and Lake inputs. All hashes were checked against the Linux copy. The publication checker was synchronized separately after the proof run. External dependencies were reused. This was not an offline rebuild of the entire toolchain.

| Check | Recorded outcome |
|---|---|
| [Lake build](v0.3.0/build) | Exit 0, 5,153 jobs. |
| [Expanded statement](v0.3.0/expanded) and [rotation audit](v0.3.0/rotation.log) | Lean accepted the expanded target. Ten supplementary rotation theorems were checked separately. |
| [Manuscript mapping](v0.3.0/map) | All 247 mapped names resolved among 911 reachable project declarations. The chapter graph has 38 numbered items. |
| [Negative tests](v0.3.0/negative) and [sandbox](v0.3.0/sandbox/verdicts.json) | Six deliberate faults rejected. Correct probe exited 0, changed target exited 1 as required. |
| [Reduction](v0.3.0/reduction) and [column](v0.3.0/column) | Both branch comparisons exited 0. |
| [Full result](v0.3.0/full/result.json) and [inventory](v0.3.0/full/axioms.log) | Exit 0. Checked 613 public theorems and lemmas, including the main theorem. Only `propext`, `Classical.choice` and `Quot.sound` occur. |
| [Independent question](v0.3.0/full/comparator.log) and [separate reference](v0.3.0/full/comparison-reference.log) | Both comparisons passed. The [reference](v0.3.0/full/reference.log) shares the geometric library. |
| [Second kernel](v0.3.0/nanoda/result.json) and [transcript](v0.3.0/nanoda/comparator.log) | nanoda 0.4.17 and Lean 4.36.0 accepted the same exported main theorem. |
| [PDF checks](review/pdf-0.3.0.log) | 29 pages, 56 bookmarks, 38 numbered items, 14 distinct external targets. |

The expected warning in the primary comparison is for the single question-only placeholder in [PalomarChallenge.lean](../PalomarChallenge.lean). It is absent from the solution, reference and geometric library. The public theorem inventory excludes the question. The verifier also checks that restoring the pre-module header of the frozen definition yields the previous digest.

## Hosted verification and scope

Check the exact commit in [project CI](https://github.com/Global-128/weak-fivefold-lean/actions/workflows/verify.yml) and [mechanical preflight](https://github.com/Global-128/weak-fivefold-lean/actions/workflows/palomar.yml). Release notes record the hosted outcomes for published snapshots. The earlier [0.2.0 report](https://github.com/Global-128/weak-fivefold-lean/blob/f54326ccb583eabb34fc5587d115f65422095a21/verification/REPORT.md) documents the original sandbox failure and repair. Earlier logs outside the versioned folder are retained for those builds.

Both kernels rely on the exported statement. The [statement audit](../docs/STATEMENT.md) explains the matrix convention and the remaining comparison to the informal conjecture. The English argument, source fidelity, [priority](../PRIORITY.md) and [registry review](../docs/PALOMAR.md) require separate judgments. No independent human mathematical review or Palomar registration is claimed. See [reproduction instructions](../docs/VERIFICATION.md).
