# Verification guide · v0.3.1

The proof of `Fivefold.weak_fivefold` lives in [Solution.lean](../Solution.lean).
The [judge module](../PalomarChallenge.lean) contains one deliberate `sorry`
for the expected declaration in a separate environment. The default build
excludes that module. The solution, proof library and second proof assembly
contain no placeholders. No proof module may import the judge.

The [v0.3.1 manifest](../verification/v0.3.1/sources.sha256) pins this edition.
The Lean files are unchanged from v0.3.0. Keep the supplied [v0.3.0 receipts](../verification/v0.3.0/) separate from
reproduction logs. The earlier `certified`, `certified-full` and
`certified-nanoda` directories describe the earlier file layout.

## Fresh Linux checkout

Use an ordinary Linux account with working user namespaces, bubblewrap, Git, Python 3.10 or newer, and an elan installation. Start in a new copy of the project with no project build tree. Keep the lock files and the frozen statement unchanged. A release archive can be checked against its adjacent SHA-256 file before unpacking.

```sh
set -eu
sha256sum -c verification/v0.3.0/sources.sha256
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
python3 scripts/verify.py --out verification/repro-inventory
python3 scripts/check_sandbox.py --out verification/repro-controls
lake comparator --config=comparator-reduction.json
lake comparator --config=comparator-column.json
python3 scripts/verify.py --full --out verification/reproduction
cat verification/reproduction/result.json
python3 scripts/check_nanoda.py --out verification/repro-nanoda
cat verification/repro-nanoda/result.json
```

[The cache script](../scripts/cache.py) asks the official Mathlib cache for
the transitive closure of the direct Mathlib imports in the frozen definitions
and proof library. The toolchain, operating system and precompiled dependencies
are part of this reproduction environment. A clean project build may reuse the
pinned Mathlib cache. The [v0.3.0 default build](../verification/v0.3.0/build)
completed 5,153 Lake jobs. The separate comparison runs check the
[three-way reduction](../verification/v0.3.0/reduction) and the
[two-ray case](../verification/v0.3.0/column).

## How to read the results

The full verifier must exit 0. It writes an intermediate report before running
Comparator. Check the [final report](../verification/v0.3.0/full/result.json)
for all five fields below.

| Field | Required value |
|---|---|
| `mode` | `full` |
| `main_theorem_in_inventory` | `true` |
| `reference_comparison` | `passed` |
| `challenge_module` | `PalomarChallenge` |
| `comparator` | `passed` |

The full verifier checks two comparisons, in the following order.

1. The [reference configuration](../comparator-reference.json) compares
   [Reference.lean](../Reference.lean) and [Solution.lean](../Solution.lean).
   The reference constructs a model from a hypothetical counterexample and
   splits it into three cases. The solution uses equivalences. Both share
   geometric lemmas. See the [reference axiom report](../verification/v0.3.0/full/reference.log)
   and [comparison transcript](../verification/v0.3.0/full/comparison-reference.log).
2. The [primary configuration](../comparator.json) compares the solution with
   [PalomarChallenge.lean](../PalomarChallenge.lean). Its only imports come from
   Mathlib. The verifier checks that its definitions reproduce [Challenge.lean](../Challenge.lean)
   exactly, followed by the fixed judge declaration. Comparator checks the
   submitted proof against that target. See the [primary transcript](../verification/v0.3.0/full/comparator.log).
   Compiling the judge can report the deliberate placeholder. Any dependency
   on `sorryAx` in the submitted proof would fail the axiom check.

The separate [nanoda driver](NANODA.md) requires both kernels to accept the
same export against the primary configuration. A local check or a GitHub
preflight does not establish registration by Palomar.

## Windows and WSL 2

On Windows, run `lake build` and `python scripts/verify.py --out verification/repro-win`.
The latter records `partial` because it omits the Linux sandboxed comparisons.
Use a separate checkout inside WSL 2 for the Linux commands above. The following
PowerShell example assumes a prepared Linux checkout under `/home/verifier/weak-fivefold-lean`.
Replace the distribution, account and checkout directory with the actual values.

```powershell
wsl.exe -d Fivefold-Ubuntu -u verifier --cd /home/verifier/weak-fivefold-lean --exec bash -lc 'python3 scripts/verify.py --full --out verification/recheck'
$LASTEXITCODE
```

Keep the Windows and Linux build trees separate. For a namespace or bubblewrap
failure, run `scripts/check_sandbox.py` under the same unprivileged account.
Keep sandboxing enabled.

## Review the specification and controls

- Retain trusted copies of the definitions, judge, reference, verifier, Comparator
  configurations and dependency locks. The [statement audit](STATEMENT.md)
  lists the LF-normalized SHA-256 digests for both editions and explains the
  module-header migration. The [expanded example](ExpandedTarget.lean) spells
  out the quantifiers and rotation matrix independently of the named predicates.
- Inspect [Axioms.lean](../Axioms.lean) and compare the
  [inventory output](../verification/v0.3.0/full/axioms.log) with the declarations.
  Each axiom query is transitive through private helpers. Name discovery follows
  project source conventions. After an intentional change in declarations,
  maintainers can use `python3 scripts/verify.py --regenerate` and review the diff.
  Reproduction uses the shipped inventory.
- [Six negative controls](../scripts/test_verifier.py) test rejection of an open
  cluster boundary, a changed judge theorem, importing the judge into the solution,
  a stale inventory, an extra axiom and a missing axiom report. All mutations
  occur in temporary copies. See the [six recorded rejections](../verification/v0.3.0/negative).
- [Two sandbox controls](../scripts/check_sandbox.py) compare different proofs
  of the same statement and then change the statement to another provable one.
  The expected [exit codes](../verification/v0.3.0/sandbox/verdicts.json) are
  0 and 1 respectively. The second log must also identify the changed statement.
- The [input manifest](../verification/v0.3.0/sources.sha256) checks file
  integrity for this edition. A digest shipped alongside a file does not
  authenticate its author.

## Hosted checks and isolation

The [workflow](../.github/workflows/verify.yml) runs on branch pushes, pull requests and manual dispatches. The [Actions page](https://github.com/Global-128/weak-fivefold-lean/actions/workflows/verify.yml) lists each commit separately. The first public run stopped at UID mapping. The public inventory now runs before the sandbox step. The preflight tests user and network namespaces under the runner account. On a restricted Ubuntu runner, the workflow loads an AppArmor rule for one root-owned copy of bubblewrap and sets Lake's `COMPARATOR_BWRAP` for later steps. It makes no host-wide sysctl change. If the probe still fails, the job stops.

Both sandbox controls must report the expected verdicts. An exit code of 1 for the changed theorem counts only if the log records a statement mismatch. The full comparison and the [nanoda recheck](NANODA.md) must both pass. The workflow uploads logs even on failure. Check the two result files in `ci-full/` and `ci-nanoda/` for the exact run. The shipped local logs are preserved separately.

## Publication metadata

Run `python3 scripts/check_publication.py` with PyYAML and jsonschema installed. The script checks the pinned CFF 1.2.0 and formalization v0.4 schemas, citation, project links, Apache-2.0 license, author and maintainer attribution and the completeness and contents of the input manifest. This metadata check is separate from the proof. See the [paper tools](../paper/tools/README.md) for the independent PDF check.

## Manuscript checks

The 38 headings in the chapter files must agree with the identifiers and titles in [proof-dag.json](proof-dag.json). The combined Markdown must be the ordered concatenation of those sources. `docs/check_proof_dag.py` checks the headings, the combined text, the graph, and the Mermaid diagram. The two views are generated by [render_map.py](render_map.py). A check run without `--write` reports drift without modifying anything.

[Dependencies.lean](Dependencies.lean) is an audit tool outside the proof imports. It uses `import all` for the project modules to read proof bodies that a normal module import would hide. Starting at `Fivefold.weak_fivefold`, it follows constants in declaration types and values through the project's public and private namespaces. Run `lake env lean docs/Dependencies.lean` for its listing. It omits traversal into external library namespaces. The [v0.3.0 run](../verification/v0.3.0/map) resolved all 247 mapped names among 911 visited declarations. The visited names include definitions, projections and generated helpers. Their count differs from the number of theorems in the axiom inventory. The [name check](check_map.py) also invokes Lean on each listed declaration. A successful run means that the named support exists and lies on the project dependency path. It does not check an English proof for logical equivalence.

The [paper build guide](../paper/tools/README.md) explains how to regenerate all reader formats. The [earlier draft](../history/README.md) is excluded from the current graph, build and manuscript checks.
