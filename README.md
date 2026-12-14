# Formal research

Private workspace for machine-checked mathematical research. No public disclosure or priority claim.

Lean 4.33.0 and Mathlib are pinned. The initial dependency manifest was assembled from Mathlib's pinned manifest; CI must validate it. Install [elan](https://lean-lang.org/install/) and run:

```sh
lake exe cache get
lake build
lake env leanchecker --fresh FormalResearch
lake env lean FormalResearch/Audit.lean
python3 scripts/check_imports.py
```

CI builds the project, checks the kernel environment and audits transitive axioms. The initial split lemma is a small proof candidate, not the complete offset-segment theorem. No successful check is claimed until observed.

- [AGENTS.md](AGENTS.md): rules for independent formalization agents.
- [RESEARCH.md](RESEARCH.md): original research and verification status.
- FormalResearch/Discrete, Quantum, InformationTheory, Optimization: proof modules.
- Papers, PriorArt, Counterexamples: private notes and research evidence.

Work in separate branches and draft PRs. Keep assumptions explicit and record proof gaps. A machine-checked theorem does not establish novelty or practical relevance.
