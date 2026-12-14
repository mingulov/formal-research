# Research index

Original private notebooks: [impwaf](https://github.com/mingulov/impwaf). All claims are candidates. No full theorem is verified at bootstrap.

| Candidate | Source | Status |
|---|---|---|
| Chronological prefix sharing, pointwise predecessor dominance | [#12](https://github.com/mingulov/impwaf/pull/12) | Not started |
| Robust charging minimax / nonmonotone labels | [#12](https://github.com/mingulov/impwaf/pull/12) | Not started |
| Moving-arc discrepancy | [#13](https://github.com/mingulov/impwaf/pull/13) | Not started |
| Metric tours on finite abelian groups | [#14](https://github.com/mingulov/impwaf/pull/14) | Theorem checked: sharp 10/9 and 3/2 bounds |
| Linear offset maximum-segment index | [#15](https://github.com/mingulov/impwaf/pull/15) | Local split lemma candidate, checks pending |
| Streaming MPHF construction | [#16](https://github.com/mingulov/impwaf/pull/16) | Not started |
| Ordinary vs composable pattern counting | [#17](https://github.com/mingulov/impwaf/pull/17) | Not started |
| Positive indecomposable tensor square | [#18](https://github.com/mingulov/impwaf/pull/18), QUBIT_QUTRIT.md | Not started |
| Binary information combining | #18, ERASURE.md | Not started |
| Qubit capacity horizon | #18, QUANTUM_HORIZON.md | Not started |
| Fisher information and secret key | #18, FISHER_KEY.md | Not started |
| Secret key at rank ≤4 | #18, RANK_FOUR.md | Not started |

Initial lemma: FormalResearch.Discrete.positive_left_of_shortest_split captures only the local positive-score argument in linear.md (#15), not the full cut certificate, algorithm or complexity claim.

For each future proof record the original commit, exact declaration and statement mapping, missing lemmas, check results, and remaining gaps. Status: not started / counterexample / conditional / lemma checked / theorem checked / independently reviewed.

## Sharp metric TSP ratios on finite abelian groups

Source: [#14, abelian.md](https://github.com/mingulov/impwaf/blob/938fbb9f22f699588a9399d9722f9311b84be9d1/research/2026-12-14-cobalt/abelian.md)
at `938fbb9f22f699588a9399d9722f9311b84be9d1`, especially §§1–5.
Namespace: `FormalResearch.Discrete.AbelianTSP`.

### Claim mapping

The integral and LP formulations match #14 §1: the directed arc rows and columns each sum to one; in the undirected convention an edge has weight 2p(x,y), for symmetric p. The LP objective charges both directions, thus counts each undirected edge once. Words list steps, not vertices; starts are the source vertices. The exact length, coverage, and zero displacement imply no repeated vertex, no loops and closure.

* `Metric` has exactly zero cost at zero, strict positivity elsewhere, and the triangle inequality. `Metric.Symmetric` is separate. `Cycle.hamiltonian` and `Cycle.no_zero` supply the vertex interpretation at H=0. Normalizing the first vertex to zero loses nothing by translation invariance.
* `Feasible.crossing_lb` and `Greedy.lower` sum the actual proper nonempty cuts over quotient cosets. `budget` retains any remaining LP cost in excess of the last threshold. The induction therefore rounds **every feasible point**, without presupposing a formula for the optimum or a solver. `next_extension` proves that every selected step generates an extension with the specified representatives, order, and subgroup-index factor.
* `Extension.lift_directed`, `lift_symmetric`, `lift_balanced`, and `close_word` give actual words of exactly the prescribed length, with closing displacement absorbed in their last edge. `two_level_snake` replaces the splice in the notebook by an explicit traversal with the same price and two crossings per seam. `threshold_failure` and `exceptional_three` check the small products that cannot use a direct lift.
* `directed_upper`: for any finite abelian group of order n≥3 and any feasible directed point, some tour has 2n·cost ≤ (3n−2)·price. In particular every finite ratio is strictly below 3/2 for positive distances. `symmetric_upper`: with symmetric prices some tour has 9·cost ≤ 10·price. This holds even before restricting to symmetric LP points.
* `symmetric_sharp` proves LP optimum 9 and tour optimum 10, both with witnesses, on the symmetric six-point instance. Its integral lower bound pairs consecutive moves: a pair cannot backtrack, and three pairs of weight three would have odd total displacement.
* `directed_sharp` proves exact LP and tour optima 4r+2 and 6r on every Z/(2r), r≥3. `stripes_feasible` proves all proper nonempty cuts, not just subgroup cuts. `forward_min` and `forward_add` prove the least nonnegative representative excluding one gives a metric. Parity and its complement give the LP lower bound. Integral totals are multiples of 2r and strictly exceed 4r; the finite-order improvement pins down 6r. `directed_supremum` quantifies over every real q < 3/2, exhibiting a cyclic instance whose tours all cost strictly more than q times a feasible price.

This verifies the two sharp worst-case ratios, including symmetric attainment and the directed supremum. It does **not** claim the independent equality-instance classification, the asymptotic symmetric blow-up, the matching LP formula on every group, a runtime bound, the separate exact two-stripe solver, or novelty.

### Counterexample search and recovery

Before formalization, independent bitmask Held–Karp was compared with the greedy lower bound on 312 small translation-invariant metrics (891,024 transitions), and 98 directed weight tables passed triangle checks. The explicit two-level snake was tested across 8,816 twisted extensions (4,658 balanced cases). A separate enumeration of the six-point instance saw 120 rooted permutations, 18 attaining ten, and all 62 nontrivial cuts. Directed fractional witnesses passed every nontrivial cut for r=3 through 9. These are exploratory checks, not premises.

Lean 4.33.0 / pinned Mathlib. `lake build` completed successfully (1264 jobs). The audit listed 116 named tour theorems; the five headline declarations each use `[propext, Classical.choice, Quot.sound]` only. Fresh kernel replay and import checking both exited 0. No extra dependencies. The starter proof’s umbrella import is narrowed without changing its statement.

```sh
lake exe cache get Mathlib.Data.Real.Basic Mathlib.GroupTheory.Index Mathlib.Tactic.Linarith Mathlib.Tactic.Abel Mathlib.Tactic.Ring Mathlib.GroupTheory.OrderOfElement Mathlib.Algebra.BigOperators.Field Mathlib.GroupTheory.QuotientGroup.Defs Mathlib.Tactic.FinCases Mathlib.Tactic.FieldSimp Mathlib.Data.ZMod.Basic Mathlib.Algebra.Order.Archimedean.Real.Basic
lake build
lake env lean FormalResearch/Audit.lean
lake env leanchecker --fresh FormalResearch
python3 scripts/check_imports.py
```
