# Palomar readiness for 0.3.0

**No registry submission has been made.** This repository can run the mechanical checks independently. The recorded human contributions leave an authorship requirement unresolved.

## Attribution and eligibility

The pinned [contribution rules](https://github.com/PalomarRegistry/PalomarPolicy/blob/bd389d234fd153cc8b94b1721055cc11df37d4ce/CONTRIBUTING.md#L515-L538) reserve both author and responsible maintainer fields for humans and require a nonempty author list. The [metadata review](https://github.com/PalomarRegistry/PalomarPolicy/blob/bd389d234fd153cc8b94b1721055cc11df37d4ce/prompts/01-metadata.md#L31-L40) distinguishes the roles and checks them editorially. A schema can validate a string without establishing who did the work.

[Global-128](https://github.com/Global-128) selected the topic, organized the work, specified acceptance criteria and maintains the deposit. AI assistants devised and implemented the formalization. See [the contribution record](../CONTRIBUTIONS.md). The public [metadata](../formalization.yaml) uses the project citation label for this research deposit, explicitly marked as such. That label cannot serve as a human author for registration. Neither the proposer of the conjecture nor an independent reviewer should be added simply to satisfy a field.

Before submission, establish a documented basis for human formalization authorship under the applicable policy, or obtain an applicable alternative from the registry. Record the actual work, responsibility and consent of any author. Update the metadata, attribution and readiness notes consistently, review the exact source, and repeat the checks on the resulting commit. If the issue remains unresolved, keep this as a public research deposit. No registry ID, acceptance, external review, or priority follows from a workflow result.

## What is ready for testing?

- [License](../LICENSE) and [notices](../NOTICE) cover the original material and identify third-party terms. The [metadata](../formalization.yaml) records classification, the conjecture source, the earlier paper being ported, automation, limitations and review status. The paper and formalization were developed together.
- [Challenge](../Challenge.lean) fixes the definitions. [PalomarChallenge](../PalomarChallenge.lean) duplicates those definitions exactly and adds one question with one intentional `sorry`. It depends only on Mathlib. It is built separately. [Solution](../Solution.lean) and [Reference](../Reference.lean) contain actual proofs in separate environments. Neither imports the question. The [verifier](../scripts/verify.py) checks the frozen source, exact question, import isolation, inventory and comparisons.
- [Primary Comparator configuration](../comparator.json) compares the question with the solution. The [reference check](../comparator-reference.json) compares a separate proof assembly with the same solution. [nanoda](NANODA.md) checks the primary export. The [reproduction guide](VERIFICATION.md) covers the ordinary controls and build.

## How to reproduce the additional preflight

The [manual GitHub workflow](../.github/workflows/palomar.yml) calls [PalomarSubmission at c24b5f1](https://github.com/PalomarRegistry/PalomarSubmission/blob/c24b5f1d249c7ada417b13c4875b126a40b693eb/.github/workflows/submission.yml#L11-L53) in full mode on the selected commit, using the repository maintainer's authorization. It has read-only repository access and no registry credentials. A maintainer with Actions permission can run it from the [workflow page](https://github.com/Global-128/weak-fivefold-lean/actions/workflows/palomar.yml) or with

```sh
gh workflow run palomar.yml -R Global-128/weak-fivefold-lean --ref main
gh run list -R Global-128/weak-fivefold-lean --workflow palomar.yml
```

Match the run's full head SHA to the intended commit. Inspect the jobs and downloaded report, including any warnings or pending checks. Mechanical preflight is predictive only. The registry's own verification, editorial assessment and registration are separate steps. A later pipeline revision or execution profile can change the outcome.
