# Formal research instructions

## Public research workflow

This is a public Lean research workspace. Treat branches, draft PRs, logs and artifacts as public. Keep private notes, credentials and unpublished third-party material out of them. Use public references or self-contained statements.

- Work on a separate branch and maintain one draft PR per research direction. Open it early so CI checks subsequent pushes. Update the same PR as the proof evolves. Never push directly to main.
- Keep the PR in draft until the owner requests review readiness. Summarize the precise claim, assumptions, remaining gaps, checks and recovery steps. Identify any dependency on another PR.
- Merge only after Denis Mingulov explicitly authorizes that specific PR and the current revision passes CI. If the code changes after approval, obtain fresh permission. Never enable auto-merge or bypass checks. Green CI alone grants no permission.
- Selected completed results belong in [mingulov/math](https://github.com/mingulov/math). Obtain separate permission before transferring work, publishing externally or creating a release.

## Formalization standards

- Read the original proof and look for counterexamples before formalizing. Map every assumption and conclusion to the original statement, with source commit.
- Pin Lean, Mathlib and additional dependencies; commit the resolved Lake manifest. Coordinate toolchain changes separately.
- Put completed modules under FormalResearch/<area>/, namespace FormalResearch; directly import them from FormalResearch.lean. Keep unfinished work as notes or explicitly conditional lemmas.
- No sorry, admit, custom axioms, native_decide, unchecked native computation, unsafe proof construction or hidden assumptions. Kernel-checked decide is acceptable. Only propext, Classical.choice and Quot.sound are allowed as standard axioms.
- Add #print axioms for each claimed result to FormalResearch/Audit.lean. Record precise declaration, source, status, remaining gaps and actual check results in RESEARCH.md.
- Run lake build, lake env lean FormalResearch/Audit.lean and lake env leanchecker --fresh FormalResearch. Do not claim unrun checks passed.
- A finite certificate is not a full theorem unless its soundness and universal quantifiers are proven. A Lean proof does not establish novelty or practical significance.
- For quantum results, investigate existing compatible formalization libraries before rebuilding infrastructure. Prioritize decisive new algebraic lemmas where full operational definitions are missing.
- Preserve negative results and recovery instructions after each meaningful iteration.

## CI and release policy

- Run Lean proof checks on every pull request, including drafts, on pushes to main and on manual dispatch. For a branch without a PR, use manual dispatch if verification is needed. Cancel superseded runs for the same ref.
- Before merge, verify that the latest PR run of **Lean proof checks / verify** succeeded. Recheck after base changes that affect the proof. Report failures, cancellations and pending runs accurately.
- Require a pinned Lean and Mathlib build, fresh kernel replay, the project-wide axiom allowlist, named theorem dependency reports and `python3 scripts/check_imports.py`. Do not relax these checks to get a green build.
- Pin external actions by full commit SHA. Use read-only repository permissions and no persisted checkout credentials. Keep PR verification independent of secrets. Mathlib caching is allowed. Rebuild project proofs from source.
- CI verifies research only. Do not configure automatic deployments, releases or publication.
