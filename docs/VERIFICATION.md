# Verification guide

## Fresh Linux checkout

Use an ordinary Linux account with working user namespaces, bubblewrap, Git, Python 3.10 or newer, and an elan installation. Start in a new copy of the project with no project build tree. Keep the lock files and the frozen statement unchanged. A release archive can be checked against its adjacent SHA-256 file before unpacking.

```sh
set -eu
lean --version
lake --version
bwrap --version
python3 scripts/cache.py
lake build
python3 docs/check_proof_dag.py
python3 docs/check_map.py
python3 scripts/check_bounds.py
python3 scripts/test_verifier.py
lake env lean docs/ExpandedTarget.lean
python3 scripts/check_rotation.py --log verification/repro-rotation.log
python3 scripts/check_sandbox.py --out verification/repro-controls
lake comparator --config=comparator-reduction.json
lake comparator --config=comparator-column.json
python3 scripts/verify.py --full --out verification/reproduction
cat verification/reproduction/result.json
python3 scripts/check_nanoda.py --out verification/repro-nanoda
cat verification/repro-nanoda/result.json
```

`scripts/cache.py` asks the official Mathlib cache for the transitive closure of the direct imports. The supplied [receipt](../verification/certified/setup.log) records the nine pinned checkouts, host environment and absence of prior project outputs. The [cache log](../verification/certified/cache.log) records 2,504 cached files. Lean, Lake, the operating system and the precompiled dependency cache are part of this reproduction environment.

The full command must exit 0. Check for `"mode": "full"`, `"main_theorem_in_inventory": true` and `"comparator": "passed"`. The command writes an intermediate report before invoking Comparator. A successful build or the intermediate report alone is insufficient. The run records the reference axiom check and the Comparator transcript in the same output directory. Review logs from new runs separately from the shipped receipts.

## Windows and WSL 2

Windows can run `lake build` and `python scripts/verify.py --out verification/repro-win`. The latter uses the mode label `partial` for a run that omits Comparator even when the main theorem was compiled. The sandbox requires Linux. The tested installation uses this PowerShell command against the Linux snapshot.

```powershell
wsl.exe -d Fivefold-Ubuntu -u verifier --cd /home/verifier/submission --exec bash -lc 'python3 scripts/verify.py --full --out verification/recheck'
$LASTEXITCODE
```

The Linux snapshot is separate from the Windows working tree. For changed sources, create a fresh Linux checkout and repeat the first section. Keep Windows and Linux build trees separate. A namespace or bubblewrap failure is an environment error. Check `scripts/check_sandbox.py` under the same unprivileged account. Retain sandboxing throughout.

## Review the statement before judging a submission

1. Retain a trusted copy of [Challenge.lean](../Challenge.lean), the reference module, the verification code, Comparator configuration and dependency locks. The LF-normalized challenge digest is `6ef450dba8ad01f6f776b688c9c086b2b4b3786bfe7da418514a899dd4415b8a`. Verify it against the intended problem. The [expanded example](ExpandedTarget.lean) spells out all quantifiers and the rotation matrix independently of the named predicates.
2. [Solution](../Solution.lean) and [Reference](../Reference.lean) each define the same public name in separate modules. Check them in separate Lean environments. The former uses equivalences and the latter constructs the counterexample model and applies trichotomy directly. Neither imports the other. Both share the geometric lemmas. The kernel checks the proof term and Comparator checks the target against the reference with the permitted axiom list. There is no independent second derivation of the geometry.
3. [Axioms.lean](../Axioms.lean) records queries for the library and solution. Only after reviewing a deliberate declaration change, run `python3 scripts/verify.py --regenerate` and inspect the diff. Reproduction uses the shipped inventory. Name discovery is a source convention, and the axiom query for each named result is transitive through its private helpers.
4. Run the four negative verifier controls and the two sandbox controls. The sandbox test checks that two different proofs of one statement pass and that a different, provable statement fails. The proof graph checker tests data consistency. The declaration checker resolves the listed names and requires them to be reachable from the submitted theorem. Semantic correspondence between prose and formulas requires human review.
5. From the release root, `sha256sum -c verification/certified/sources.sha256` checks the precise 77 inputs to the clean Linux run for this revision. The additional review files, rendered manuscript and receipts are covered by the archive checksum. A digest delivered with an archive detects accidental changes but does not authenticate its author.

## Hosted checks and isolation

The [workflow](../.github/workflows/verify.yml) runs on branch pushes, pull requests and manual dispatches. The [Actions page](https://github.com/Global-128/weak-fivefold-lean/actions/workflows/verify.yml) lists each commit separately. The first public run stopped at UID mapping. The public inventory now runs before the sandbox step. The preflight tests user and network namespaces under the runner account. On a restricted Ubuntu runner, the workflow loads an AppArmor rule for one root-owned copy of bubblewrap and sets Lake's `COMPARATOR_BWRAP` for later steps. It makes no host-wide sysctl change. If the probe still fails, the job stops.

Both sandbox controls must report the expected verdicts. An exit code of 1 for the changed theorem counts only if the log records a statement mismatch. The full comparison and the [nanoda recheck](NANODA.md) must both pass. The workflow uploads logs even on failure. Check the two result files in `ci-full/` and `ci-nanoda/` for the exact run. The shipped local logs are preserved separately.

## Publication metadata

Run `python3 scripts/check_publication.py` with PyYAML and jsonschema installed. This fetches the CFF 1.2.0 and formalization v0.4 schemas at pinned commits, verifies their hashes and checks the citation, project links, rights notice and 77 proof inputs. This metadata check is separate from the proof. See the [paper tools](../paper/tools/README.md) for the independent PDF check.

## Manuscript checks

The 38 headings in the chapter files must agree with the identifiers and titles in [proof-dag.json](proof-dag.json). The combined Markdown must be the ordered concatenation of those sources. `docs/check_proof_dag.py` checks the headings, the combined text, the graph, and the Mermaid diagram. The two views are generated by [render_map.py](render_map.py). A check run without `--write` reports drift without modifying anything.

[Dependencies.lean](Dependencies.lean) is an audit tool outside the proof imports. Starting at `Fivefold.weak_fivefold`, it follows constants in declaration types and values through the project's public and private namespaces. Run `lake env lean docs/Dependencies.lean` for its listing. It omits traversal into external library namespaces. The visited names include definitions, projections and generated helpers. Their count differs from the number of theorems in the axiom inventory. The [name check](check_map.py) also invokes Lean on each listed declaration. A successful run means that the named support exists and lies on the project dependency path. It does not check an English proof for logical equivalence.

The [paper build guide](../paper/tools/README.md) explains how to regenerate all reader formats. The [earlier draft](../history/README.md) is excluded from the current graph, build and manuscript checks.
