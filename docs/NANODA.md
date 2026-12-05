# Recheck the main theorem with nanoda

The recorded [local result](../verification/certified-nanoda/result.json)
and [Comparator transcript](../verification/certified-nanoda/comparator.log)
show acceptance by nanoda 0.4.17 and Lean 4.36.0 on x86-64 Linux under WSL 2.
This run reused an isolated copy of the earlier build after checking all
77 entries in the [input manifest](../verification/certified/sources.sha256).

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
that export. Comparator checks the statement against `Reference` and enforces
the allowed axioms. The [full verification](VERIFICATION.md) separately audits
all public theorem and lemma dependencies. The additional kernel check
covers the export rooted at `Fivefold.weak_fivefold`.

Both kernels rely on the same exporter and on the chosen statement. The
reference and solution share geometric lemmas. A reader still needs to
[compare the statement with the conjecture](STATEMENT.md) and review the
manuscript. The executable digest identifies the binary used in a run.
It does not establish the integrity of the toolchain supply chain.
