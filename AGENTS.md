# Formal research instructions

Private work only. One research branch and living draft PR per direction. No publication or merge without authorization.

- Read the original proof and look for counterexamples before formalizing. Map every assumption and conclusion to the original statement, with source commit.
- Pin Lean, Mathlib and additional dependencies; commit the resolved Lake manifest. Coordinate toolchain changes separately.
- Put completed modules under FormalResearch/<area>/, namespace FormalResearch; directly import them from FormalResearch.lean. Keep unfinished work as notes or explicitly conditional lemmas.
- No sorry, admit, custom axioms, native_decide, unchecked native computation, unsafe proof construction or hidden assumptions. Kernel-checked decide is acceptable. Only propext, Classical.choice and Quot.sound are allowed as standard axioms.
- Add #print axioms for each claimed result to FormalResearch/Audit.lean. Record precise declaration, source, status, remaining gaps and actual check results in RESEARCH.md.
- Run lake build, lake env lean FormalResearch/Audit.lean and lake env leanchecker --fresh FormalResearch. Do not claim unrun checks passed.
- A finite certificate is not a full theorem unless its soundness and universal quantifiers are proven. A Lean proof does not establish novelty or practical significance.
- For quantum results, investigate existing compatible formalization libraries before rebuilding infrastructure. Prioritize decisive new algebraic lemmas where full operational definitions are missing.
- Preserve negative results and recovery instructions after each meaningful iteration.

Start with chronological prefix sharing, offset maximum segments, and the qubit-to-qutrit integer certificate.
