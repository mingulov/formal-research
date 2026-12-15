# Research index

Original private notebooks: [impwaf](https://github.com/mingulov/impwaf). All claims are candidates. No full theorem is verified at bootstrap.

| Candidate | Source | Status |
|---|---|---|
| Chronological prefix sharing, pointwise predecessor dominance | [#12](https://github.com/mingulov/impwaf/pull/12) | Not started |
| Robust charging minimax / nonmonotone labels | [#12](https://github.com/mingulov/impwaf/pull/12) | Not started |
| Moving-arc discrepancy | [#13](https://github.com/mingulov/impwaf/pull/13) | Not started |
| Metric tours on finite abelian groups | [#14](https://github.com/mingulov/impwaf/pull/14) | Not started |
| Linear offset maximum-segment index | [#15](https://github.com/mingulov/impwaf/pull/15) | Local split lemma candidate, checks pending |
| Streaming MPHF construction | [#16](https://github.com/mingulov/impwaf/pull/16) | Not started |
| Tight-cycle density, upper exponent | [#17](https://github.com/mingulov/impwaf/pull/17), BRIDGE + SCANS §3 | Theorem checked for simple hypergraphs and finite ordered relations (uniform labels); see below |
| Ordinary vs composable pattern counting | [#17](https://github.com/mingulov/impwaf/pull/17) | Not started |
| Positive indecomposable tensor square | [#18](https://github.com/mingulov/impwaf/pull/18), QUBIT_QUTRIT.md | Not started |
| Binary information combining | #18, ERASURE.md | Not started |
| Qubit capacity horizon | #18, QUANTUM_HORIZON.md | Not started |
| Fisher information and secret key | #18, FISHER_KEY.md | Not started |
| Secret key at rank ≤4 | #18, RANK_FOUR.md | Not started |

Initial lemma: FormalResearch.Discrete.positive_left_of_shortest_split captures only the local positive-score argument in linear.md (#15), not the full cut certificate, algorithm or complexity claim.

For each future proof record the original commit, exact declaration and statement mapping, missing lemmas, check results, and remaining gaps. Status: not started / counterexample / conditional / lemma checked / theorem checked / independently reviewed.

## Tight-cycle upper bound (15 Dec 2026)

Source: private [BRIDGE](https://github.com/mingulov/impwaf/blob/edb0e6a841f589fc3eaed3db2efa7aa3c03258d4/research/2026-12-14-trust-saffron/BRIDGE.md)
for the model, with the **stronger** constant and proof in
[SCANS §3](https://github.com/mingulov/impwaf/blob/edb0e6a841f589fc3eaed3db2efa7aa3c03258d4/research/2026-12-14-trust-saffron/SCANS.md).
The [independent review](https://github.com/mingulov/impwaf/pull/23)
was read at `535b3d9049772820a7249faad96e90f387b339dc`.
All declarations below are in `FormalResearch.Discrete.Tight`.

**Main theorem.** `tight_uniform` in `TightUniform.lean`. Let G be any
simple r-uniform hypergraph on a finite nonempty host of size n,
r ≥ 2. Put ℓ = m + 2 for arbitrary natural m. Then

    (r! |G| / n^r) ^ (rℓ + (r+1)2^r − 4r) ≤ hom(C_{rℓ}^{(r)},G) / n^(rℓ).

`triple_cycle` specializes this to 3ℓ + 20, not 3ℓ + 44. This is a
uniform additive-constant **upper bound on the exponent** in the
normalization of [Lee, §6, Conjectures 6.1 and 6.2](https://arxiv.org/pdf/2509.08680#page=19).
It is a direct finite inequality, not a Lean definition of the extremal
exponent or a proof of its matching lower bound. No claim to priority.

* `cycleHoms` counts all maps from Fin (ℓ*r) to V taking every
  consecutive r-window to an edge. `shift_val` proves that indexing is
  addition modulo ℓ*r. `shift_block` and `flat_iff` justify crossing
  block boundaries, including the final wrap. Nonadjacent labels need
  not be distinct. `ordered_card` derives the r! factor by an explicit
  equivalence with the orderings of each edge.
* `tight_cycle` in `TightCycle.lean` applies more generally to any
  ordered relation R on r labels, using |R|/n^r, even when R is empty.
  A window starting at offset k uses suffix [k,r) of its own block
  and prefix [0,k) of the next. Test the resulting tuple in fixed
  residue-class order, not in rotated order. This checkpoint uses a
  uniform finite reference, not the general product-law formulation.
* `transfer_trace`, `sweep`, `count`, `ring_iff` and `labeling`
  identify the weighted trace with the exact labelled count. In one
  sweep the intermediate tuples are **forced** by the two endpoints,
  so paths cannot overcount assignments. Using only independent
  blocks would already count four instead of two maps for r = ℓ = 2,
  R = {(0,0),(1,1)}.

**Proof route.** No Markov-chain limit, channel mixing, path gluing
axiom or positive-spectrum theorem is used. Work with finite sums.

1. `Law.log_sum` is the entropy lower bound on log of a sum, with
   explicit positivity on the support. `Law.H_clone` computes the
   entropy of conditionally resampling a copy. `partial_cube` and
   `cube` construct a law on pairs of allowed tuples, a hub and a
   uniform current tuple, with every coordinate mixture allowed and
   entropy at least 2r log n − 2^r D, D = r log n − log |R|.
   `graft_injective` proves that storing only the new pair loses no
   entropy on the relevant support.
2. `Law.fill`, `Law.forward`, `Law.backward` bound log fiber sums
   directly. `Stable.peel` brackets a maximum entropy-drop letter
   by its first and last occurrence, peeling a cyclic scan down to a
   shorter one with a skipped boundary. `Stable.cyclic` telescopes
   the losses. The maximum is over letters for the entire joint law;
   choosing separately per hub could destroy the uniform current
   marginal used in `stable_relation`.
3. `cycle_cost` charges the m middle sweeps at log |R| − (r−1)log n
   per step minus one total penalty r(2 log |R| − H(pair)). Both
   boundary links hold on the support by the cube property. This also
   handles m = 0. `indexed_bound` eliminates logarithms; only then
   does `tight_cycle` handle the empty relation by positivity of the
   exponent. The proof does not assume the edges of G or the windows
   of a sample are independent.

**Checks and recovery.** Lean 4.33.0 and Mathlib
`db584cd6d46c92f209a44c0f1c829460d327499d`. From a checkout:

```sh
lake exe cache get Mathlib.Analysis.SpecialFunctions.Log.Basic Mathlib.Data.Fintype.Perm Mathlib.Data.Fintype.Card Mathlib.Data.Fintype.Pi Mathlib.Data.Fintype.Prod Mathlib.Algebra.BigOperators.Field Mathlib.Tactic.Linarith Mathlib.Tactic.FieldSimp Mathlib.Tactic.Ring Mathlib.Tactic.Positivity
lake build
lake env lean FormalResearch/Audit.lean
lake env leanchecker --fresh FormalResearch
python3 scripts/check_imports.py
python3 scripts/check_tight_cycles.py
```

Local build: 1,964 jobs, 96 named checks including the prior result
(only propext, Classical.choice and Quot.sound). All modules imported;
the prohibited-token scan on 15 Lean files passed. Fresh kernel replay exited 0.

The independent integer control checked 2,016 inequalities for binary
labels and ℓ = 2…7 (all r = 2,3 relations and 64 seeded r = 4 relations).
It also compared 672 counts with direct enumeration on the cyclic
labels; 1,788 of 2,016 counts differ from the independent-block count.
The controls are not premises. Recover starting at `tight_uniform`,
then `tight_cycle`, `indexed_bound` and `cycle_cost`. For the positive
excess lower bound the separate FLUX construction is not formalized
here. The starter proof has a narrower import but an unchanged statement
and proof.
