# Provenance, credits and review status

## Who did the work?

The user asked for an investigation of open problems in crystallography,
selected this research direction and specified the verification and publication
requirements. The user requested a fixed statement, Lean 4 and Mathlib proofs
without placeholders or added axioms, an independent comparison, a clean build,
and a rewrite of the manuscript around the formal proof.

AI assistants developed the candidate argument in a Chinese-language exchange.
They produced the English manuscript, mathematical audit, proof dependency
graph, formal definitions, proof scripts, build and verification tools and
documentation. Cooperating agents checked parts of the development. The
software checks were executed in Windows, WSL 2 and GitHub Actions environments.
The [verification report](verification/REPORT.md) distinguishes these runs.

The project name in the [citation record](CITATION.cff) identifies the deposit.
No individual mathematical author, independent human verifier or institutional
endorsement is claimed. The repository account and Git commit identities
record publication activity. They do not establish mathematical authorship.
No new license has been granted. See [reuse and attribution](RIGHTS.md).

## What changed after formalization?

The English manuscript was revised to follow the checked proof. The main
statement was kept fixed. Several intermediate arguments changed, including
A4, C2 and F1–F3. The [comparison](DEVIATIONS.md) explains which statements
changed and where the new results are used. The [historical draft](history/README.md)
remains available for comparison. The 0.2.0 edition adds a research-status
notice, related work, a contact route and verification records.

This publication review used Codex and cooperating AI agents. The exact model
identifiers of earlier runs, the total elapsed compute and monetary costs
were not reliably recorded. [Formalization metadata](formalization.yaml)
summarizes the instructions and methods. No private conversation transcript
is included.

## What still needs review?

The project credits Nikolay Dolbilin for the conjecture. The reference list
and related-work discussion do not establish priority. There is no documented
independent human mathematical review, author endorsement or journal peer
review. Multiple AI reviews can repeat the same mistake.

Readers can help by checking [the statement](docs/STATEMENT.md) against
[Conjecture 3](https://arxiv.org/pdf/2011.00558#page=4), tracing individual
claims through the [theorem map](docs/THEOREM_MAP.md), and reporting
corrections through [GitHub Issues](https://github.com/Global-128/weak-fivefold-lean/issues).
Identify the release or commit, the affected passage and the relevant Lean
declaration, if any. Include a public reference for related work.
