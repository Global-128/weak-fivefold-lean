# Palomar submission for edition 0.3.1

[Global-128](https://github.com/Global-128) is the public handle of the human project author and responsible maintainer. Global-128 selected the problem, directed the project, set the acceptance criteria, decided what to publish and accepted responsibility for the release. AI assistants developed the argument, wrote the Lean definitions and proofs, prepared the manuscript and performed the checks. The [contribution record](../CONTRIBUTIONS.md) details those roles. There is no claim of independent human review.

## Enter the verified snapshot

For the author submitting this edition in person, open the [official submission form](https://submit.palomar-registry.org/) and use the values below. The [release notes](https://github.com/Global-128/weak-fivefold-lean/releases/tag/v0.3.1) identify the full commit and the two Actions runs.

| Form field | Value |
|---|---|
| Repository | `Global-128/weak-fivefold-lean` |
| Commit | The full 40-character SHA of the verified v0.3.1 release. Obtain it with `git rev-parse 'v0.3.1^{commit}'` in a clone containing the tag. |
| Comparator configuration | `comparator.json` |
| Project directory | Leave blank for the root. |
| Formalization metadata | Leave blank for the default `formalization.yaml`. |
| Existing Palomar ID | Leave blank for an initial submission. |
| Relationship | Choose the responsible author or maintainer option when submitting as Global-128. |

The repository contains several configurations. The primary configuration checks exactly `Fivefold.weak_fivefold`. The alternatives exercise the reference proof, an additional kernel and intermediate reductions. Inspect the preview and authenticate through GitHub as the maintainer. Keep the private status link confidential. Read the returned review and decide separately whether to complete public registration. This repository does not claim registration.

See the [Palomar policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/b7307cb279997bb4d79a10d753cac0410994465a/CONTRIBUTING.md#L516-L538) and the [submission guide](https://palomar-registry.org/how-to-submit). The registry assesses attribution, source fidelity, scope and significance independently of compilation.

## What does the verifier check?

- [License](../LICENSE) and [notices](../NOTICE) cover the original material and identify third-party terms. The [metadata](../formalization.yaml) records classification, the conjecture source, the earlier paper being ported, automation, limitations and review status. The paper and formalization were developed together.
- [Challenge](../Challenge.lean) fixes the definitions. [PalomarChallenge](../PalomarChallenge.lean) duplicates those definitions exactly and adds one question with one intentional `sorry`. It depends only on Mathlib. It is built separately. [Solution](../Solution.lean) and [Reference](../Reference.lean) contain actual proofs in separate environments. Neither imports the question. The [verifier](../scripts/verify.py) checks the frozen source, exact question, import isolation, inventory and comparisons.
- [Primary Comparator configuration](../comparator.json) compares the question with the solution. The [reference check](../comparator-reference.json) compares a separate proof assembly with the same solution. [nanoda](NANODA.md) checks the primary export. The [reproduction guide](VERIFICATION.md) covers the ordinary controls and build.

## How to reproduce the additional preflight

The [manual GitHub workflow](../.github/workflows/palomar.yml) calls [PalomarSubmission at e54accd](https://github.com/PalomarRegistry/PalomarSubmission/blob/e54accd4d2753bddebc7a485cad6f6ca73ec6df5/.github/workflows/submission.yml#L11-L53) in full mode on the selected commit, as an agent acting with the maintainer's approval. This authorization describes the preflight operator. The maintainer selects their own relationship when submitting in person. It has read-only repository access and no registry credentials. A maintainer with Actions permission can run it from the [workflow page](https://github.com/Global-128/weak-fivefold-lean/actions/workflows/palomar.yml) or with

```sh
gh workflow run palomar.yml -R Global-128/weak-fivefold-lean --ref v0.3.1
gh run list -R Global-128/weak-fivefold-lean --workflow palomar.yml
```

Match the run's full head SHA to the intended commit. Inspect the jobs and downloaded report, including any warnings or pending checks. Mechanical preflight is predictive only. The registry's own verification, editorial assessment and registration are separate steps. A later pipeline revision or execution profile can change the outcome.
