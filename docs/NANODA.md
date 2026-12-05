# Recheck the main theorem with nanoda

The v0.3.0 [machine report](../verification/v0.3.0/nanoda/result.json)
and [transcript](../verification/v0.3.0/nanoda/comparator.log) record the
acceptance of the solution by Lean 4.36.0 and nanoda 0.4.17 on x86-64 Linux.
The [source manifest](../verification/v0.3.0/sources.sha256)
identifies the inputs for this edition. The older `certified-nanoda` directory
records a run against the shared geometric reference in v0.2.0.

On Linux, follow the [verification guide](VERIFICATION.md) through the full
sandboxed run. From the same project root, run

```sh
python3 scripts/check_nanoda.py --out verification/repro-nanoda
cat verification/repro-nanoda/result.json
```

The pinned Linux Lean 4.36.0 distribution includes `leanexport` and
`nanoda_bin`. The [driver](../scripts/check_nanoda.py) puts the toolchain's
binary directory first on the subprocess search path, including when Elan
only exposes its own shims. It checks the frozen statement hash and requires
[the second configuration](../comparator-nanoda.json) to match
[the primary configuration](../comparator.json) with exactly one addition.

```json
{ "external_kernels": { "nanoda": ["nanoda_bin"] } }
```

The driver runs `lake comparator --config=comparator-nanoda.json`. It
requires exit code 0 and the three final verdicts in `comparator.log`.

```text
nanoda kernel accepts the solution
Lean default kernel accepts the solution
Your solution is okay!
```

Only after these checks does the driver write `result.json` with the
theorem, the statement hash, both checker versions, and the SHA-256 of the
nanoda executable. Reproduce in a separate output directory so the original
logs remain available. A missing checker or failed sandbox is a failed run.

## Scope

[Lake's implementation for Lean 4.36.0](https://github.com/leanprover/lean4/blob/v4.36.0/src/lake/Lake/CLI/Check.lean)
exports the solution inside the sandbox. Both the separately implemented
[nanoda checker](https://github.com/ammkrn/nanoda_lib) and Lean's kernel check
that export. Comparator compares the solution with the [isolated judge
statement](../PalomarChallenge.lean). The judge's single deliberate `sorry`
defines the expected type in a separate environment. It cannot be used to
prove the submitted theorem. Only `propext`, `Classical.choice` and
`Quot.sound` are permitted as dependencies of the solution.

This replay covers the export rooted at `Fivefold.weak_fivefold`. The
[full verification](VERIFICATION.md) separately checks the inventory and
compares the proof against [Reference.lean](../Reference.lean), which shares
geometric lemmas with the solution. The additional kernel does not supply
an independent derivation of those lemmas.

Both kernels rely on the same exporter and the chosen statement. A reader
still needs to [compare the statement with the conjecture](STATEMENT.md)
and review the manuscript. The executable digest identifies the binary used
in a run. It does not establish the integrity of the toolchain supply chain.
