# Formal research

This public workspace tracks mathematical research in progress in Lean 4. Branches and [draft pull requests](https://github.com/mingulov/formal-research/pulls) contain intermediate lemmas, proof attempts, and results under review.

**For completed results, see [mingulov/math](https://github.com/mingulov/math).** Selected results will be published there with their proofs and supporting materials.

See [RESEARCH.md](RESEARCH.md) and the relevant pull request for the scope of each result, its assumptions, and any remaining gaps. A successful Lean check verifies the formal statement under its stated assumptions. Whether that statement captures the original problem and whether the result is new require separate review.

## Reproducing the checks

Lean 4.33.0 and Mathlib are pinned. Install [elan](https://lean-lang.org/install/), check out the branch or commit you want to verify, and run the following commands from the repository root.

```sh
lake exe cache get
lake build
lake env leanchecker --fresh FormalResearch
lake env lean FormalResearch/Audit.lean
python3 scripts/check_imports.py
```

CI builds the project, checks the kernel environment, and audits transitive axioms.

## Working on a proof

Use a separate branch and draft pull request for each research direction. Keep assumptions explicit and record proof gaps. See [AGENTS.md](AGENTS.md) for the formalization guidelines.
