# Research index

Original private notebooks: [impwaf](https://github.com/mingulov/impwaf). All claims are candidates. No full theorem is verified at bootstrap.

| Candidate | Source | Status |
|---|---|---|
| Chronological prefix sharing, pointwise predecessor dominance | [#12](https://github.com/mingulov/impwaf/pull/12) | Not started |
| Robust charging minimax / nonmonotone labels | [#12](https://github.com/mingulov/impwaf/pull/12) | Theorem checked: both contracts; exact ordered separation at β=1 and α≥1/2 |
| Moving-arc discrepancy | [#13](https://github.com/mingulov/impwaf/pull/13) | Not started |
| Metric tours on finite abelian groups | [#14](https://github.com/mingulov/impwaf/pull/14) | Not started |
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

## Continuous robust charging and demand messages

Private [original cap theorem](https://github.com/mingulov/impwaf/blob/452d40a1a4db81ac29f66d2f2feae478bfacbe7e/research/2026-12-13-night-discovery/README.md#L206-L232)
and [true-demand and ordered-label theorems](https://github.com/mingulov/impwaf/blob/452d40a1a4db81ac29f66d2f2feae478bfacbe7e/research/2026-12-13-night-discovery/README.md#L266-L280)
at `452d40a1a4db81ac29f66d2f2feae478bfacbe7e` (#12). Namespace
`FormalResearch.Optimization.Charging`; no change to compiler, dependencies
or CI. The starter proof's umbrella import is narrowed, not its statement.

### Exact scope

* `Params`: real horizon/capacity F>0, tolerated fraction δ=1−α in (0,1),
  active floor β in (0,1]. Energy-time normalizes maximum speed to 1.
  `Grid` admits arbitrary finite real tariff changes in [0,F], prices in
  [0,1], with `bill` the sum of price times delivered increments. The theorem
  is in units of price spread, not a simulator or an empirical guarantee.
* `Flow` is a continuous cumulative path (monotone with unit speed bound),
  zero before a reliable first start, nominal completion by F. `Ready`
  requires at least β after the start up to reserve (1−δ)U. `Guard` means
  at every real t, delivery ≥ min(t,d)−δd. `Flow.failed_restart` proves
  safety even if an internal pause never ends. `Band` enforces guards over
  all amounts in [L,U]. In `Allowed`, L=0 for a cap, L=d for actual demand,
  with the same comparator contract. A plan uses only a message and prices;
  the one feedback event is captured by `clip d`, not a d-dependent plan.
* `Allowed` relaxes the post-reserve rate restriction. This relaxation
  favors the adversary in **both** bounds: the upper serves using physical
  paths with finitely many slopes from {0,β,1} against every relaxed
  comparator; the lower defeats even relaxed controllers with explicit
  physical comparators. `Physical.rate` gives the active rate bound on
  every segment. `Band.physical_bill` and `optimal_band` prove, rather than
  postulate, attainment by a finite physical optimizer. Compactness of all
  feasible start/path pairs gives a relaxed optimum; finite min/max affine
  envelopes restore physical rates, preserving every tariff-knot value and
  the continuous guards. `benchmark_attained` specializes to exact demand.

### Results

* `charging_minimax` for **either** contract and every K≥1: a fixed encoder
  achieves w = F/(K + 1/δ). One final-free tariff defeats every smaller
  target, even with price-aware noncontiguous encoders. `possible_iff`
  states the exact inequality in that easier, price-aware model. The lower
  bound is a literal collision on K+1 amounts, not a discretization premise.
* `Mesh.tail_upper`, `Mesh.tail_exact`, `Mesh.tail_disconnected`: with
  B=w/δ the actual-demand code sends label zero exactly on d≤B and d≥F−w;
  its fiber is disconnected when K≥2. `Mesh.cap_upper` instead merges
  the small requests into the first ordinary bin. For simplicity every
  cap bin forces the front through B; `cap_lift` justifies that variation.
  `middle_lift` uses start max(0,s−w), not a purported oracle schedule.
  `Flow.lead_ready` checks the floor before reserve and `Grid.lifted_bill`
  telescopes the actual extra cost before truncation.
* `sorted_minimax` at β=1, α≥1/2, K≥2: contiguous fibers cost exactly
  F/(K−1+1/δ). The upper fixes the code before prices. The lower allows
  any renaming and price-aware thresholds. `Strips.obstruction` uses one
  two-free-strip tariff for every z below that value, choosing ε>0 only
  after z. No endpoint at d=0 or false attainment claim is used.
  `ordered_strict` and `two_symbol_values` verify the strict price and
  K=2, α=3/4 specialization (F/5 versus F/6).

### Checks and remaining work

Before formalization, 9,425 exact rational trajectory/shift samples tested
the reserve and gain invariants; no counterexample. No sampled inference is
used. No claim for disconnected support, the later general sorted formula
with arbitrary β and α, economic replay, or any device or product.
This proof does not implement a numerical optimizer or claim novelty.

Lean 4.33.0 / pinned Mathlib. Local 1400 jobs succeeded;
named axiom reports for 127 charging theorems contain no dependencies
outside propext, Classical.choice, Quot.sound. Fresh kernel replay and
the import checker exited 0. To recover at this draft head:

```sh
lake exe cache get Mathlib.Topology.Algebra.Ring.Real Mathlib.Topology.Order.Compact Mathlib.Topology.Order.IntermediateValue Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith Mathlib.Data.Fintype.Pigeonhole
lake build
lake env lean FormalResearch/Audit.lean
lake env leanchecker --fresh FormalResearch
python3 scripts/check_imports.py
```
