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
| Ordinary vs composable pattern counting | [#17](https://github.com/mingulov/impwaf/pull/17) | Not started |
| Positive indecomposable tensor square | [#18](https://github.com/mingulov/impwaf/pull/18), QUBIT_QUTRIT.md | Not started |
| Binary information combining | #18, ERASURE.md | Theorem checked: full finite-dimensional XOR upper bound; quantitative slack on support |
| Qubit capacity horizon | #18, QUANTUM_HORIZON.md | Not started |
| Fisher information and secret key | #18, FISHER_KEY.md | Not started |
| Secret key at rank ≤4 | #18, RANK_FOUR.md | Not started |

Initial lemma: FormalResearch.Discrete.positive_left_of_shortest_split captures only the local positive-score argument in linear.md (#15), not the full cut certificate, algorithm or complexity claim.

For each future proof record the original commit, exact declaration and statement mapping, missing lemmas, check results, and remaining gaps. Status: not started / counterexample / conditional / lemma checked / theorem checked / independently reviewed.

## Binary entropy combining with quantum side information

Source: [#18, ERASURE.md §§1–2](https://github.com/mingulov/impwaf/blob/8ae969cc9e3f112bb015583d7bd60d9cd38197e9/research/2026-12-14-crypto-overnight/ERASURE.md),
`8ae969cc9e3f112bb015583d7bd60d9cd38197e9`. Namespace: `FormalResearch.Quantum.Erasure`.

### The variational step

`pointwise_classicalization` proves the comparison **before integration**
for every interpolation parameter u ∈ [0,1], with no assumed spectral data.
The inputs M,D on the first complex system satisfy M>0, Tr M=1 and M±D ≥0;
A,B on the second satisfy A>0 and A±B>0. These are precisely the
support-restricted and strictly shifted hypotheses of the source.
For a fixed u, the same finite probability law, independent of **all**
choices of A,B, provides both identities in (1), and the comparison

    ⟨M⊗I, C(u,M⊗A+D⊗B)⁻¹(M⊗I)⟩ ≥ ∑ⱼ pⱼ Tr[(A+xⱼB)⁻¹].

The law depends on u. No common eigenbasis for M,D is assumed and no
physical measurement of the first factor is asserted. Both tensor
dimensions are arbitrary finite types. The original source uses
subnormalized states (M±D)/2; these states need not have full rank.

* `pencil_action` identifies the Kronecker-sum implementation with
  (1−u)HY+uYK. `trial_lower` and `score_attained` prove the variational
  principle with the actual complex inverse. The argument includes u=0,1.
* `whitening_exists` constructs V by the spectral theorem and the positive
  square root of A⁻¹. Its columns vᵢ give Wᵢ=vᵢvᵢ* with V*AV=I,
  V*BV=diag(bᵢ), VV*=A⁻¹. These Wᵢ need not be orthogonal projections.
  `Frame.score_trial` proves the restricted formula, both the left and
  right penalties, not just its scalar or commuting case.
* `Frame.inverse_joint`, `Frame.joint_pos`, `Frame.inverse_sum` and
  `Frame.trace_inverse` undo the congruence, including a proof of
  invertibility for the joint state. `point_law` constructs the spectral
  law on the **pair of pencils**, proves positivity, normalization, support
  and the two resolvent identities for every |t|<1. `PointLaw.compare`
  then gives the displayed inequality. `metric_unperturbed` and
  `metric_identity` establish the two reference terms exactly.

Compatibility review: the [Physlib v4.33.0 QuantumInfo](https://github.com/leanprover-community/physlib/tree/v4.33.0/QuantumInfo/Entropy) entropy modules match Lean/Mathlib and define von Neumann and quantum conditional entropies for normalized states. Relative.lean includes scalar-exponent trace derivatives and DPI.lean proves data processing; neither provides the additive-shift Hessian and constrained variational reduction used here. The proof uses the pinned Mathlib matrix/inner-product library directly and changes no dependencies.

Initial independent counterexample search: random noncommuting complex
states in dimensions 2 through 4, u including both endpoints and four
shifts, gave 1,200 numerical quadratic checks. Worst relative trial
identity error 1.82·10⁻¹⁴; smallest full-minus-restricted value
−2.36·10⁻¹² (rounding range, not a proof). The 50 entropy comparisons
had minimum numerical gap 0.00183 nats. These computations are not
premises.

### Baseline on draft #6

That checkpoint proves the pointwise form of (1) and (3), the key
noncommutative comparison. The follow-up below goes beyond it. No novelty claim.

Lean 4.33.0 / pinned Mathlib. `lake build` completed successfully (2716 jobs). The audit listed 53 named erasure theorems; `pointwise_classicalization` uses `[propext, Classical.choice, Quot.sound]`. Fresh kernel replay and import checking exited 0. The starter proof’s umbrella import is narrowed without changing its statement.

```sh
lake exe cache get Mathlib.Analysis.Matrix.Order Mathlib.LinearAlgebra.Matrix.Vec Mathlib.LinearAlgebra.Matrix.Kronecker Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.Abel
lake build
lake env lean FormalResearch/Audit.lean
lake env leanchecker --fresh FormalResearch
python3 scripts/check_imports.py
```

### Independent entropy continuation (15 Dec 2026)

Based on [draft #6](https://github.com/mingulov/formal-research/pull/6)
at `6745972bf46fc2cd9010d7a466e761bf5925d710`. The pointwise proof is
unchanged. No lost or uncommitted continuation is used. Source: the
pinned ERASURE.md above, §§1–3, and [Hirche–Reeb VII.2, (73)](https://arxiv.org/pdf/1706.09752#page=15).
This is the **upper bound**, not the lower conjecture VII.1. All names
below are in `FormalResearch.Quantum.Erasure`.

**Main theorem.** `binary_xor_von_neumann` in `BlockEntropy.lean`
takes arbitrary finite-dimensional complex PSD matrices P,Q and R,S
with Tr(P+Q) = Tr(R+S) = 1. In nats, for H(T) = S(T) − S(marginal T)
and S(T) = −Re Tr(T log T), with 0 log 0 = 0, it proves

    H(T) ≤ log 2 − (log 2 − H(P ⊕ Q)) (log 2 − H(R ⊕ S)) / log 2
    T = (P ⊗ R + Q ⊗ S) ⊕ (P ⊗ S + Q ⊗ R).

It also proves that T is PSD and has trace one. These are subnormalized
bit branches; direct sums give the CQ states and adding diagonal blocks
traces out the bit. `entropy_blocks` and `conditional_eq` justify that
bridge via the characteristic polynomial, not a postulated entropy rule.
`binary_xor_entropy` is the equivalent branch formula. The product form
is where independence enters. There is no fair-prior, commutation,
full-rank, or finite-certificate assumption. For example, taking two
copies of the *same* fair bit without side information would violate
maximal parity entropy; one must not drop independence.

**Proof map.**

* `uniform_exists` extends ordinary uniform integration on continuous
  functions positively on bounded tests using Riesz extension. Arbitrary
  choices of spectral frames at different u need not be measurable.
  Only bounded comparisons, finite linearity, agreement on continuous
  tests and uniform estimates are used, not countable additivity of
  this extension. `UniformAvg.law` fixes the first family's law before
  choosing the second system, shift, or sign.
* `entropy_tangent`, `UniformAvg.gradient_delta`,
  `UniformAvg.entropyTrace_deriv` and `UniformAvg.gradient_deriv`
  prove the noncommuting trace Hessian. Independent left/right spectral
  coordinates give an exact log divided difference even at repeated
  eigenvalues. `UniformAvg.representation` proves (2) including both
  endpoints by continuity, without a power-series assumption.
* `UniformAvg.shift_comparison` integrates (3).
  `UniformAvg.shifted_comparison`, `UniformAvg.shift_bound`,
  `convex_tail` and `UniformAvg.classicalization` give (4). In
  particular the shifted functions' tail bounds and differentiation
  through the averages are proved, not hypotheses.
* `h_remainder` reproves §3 by a curvature argument for h(x) − x²/2.
  `UniformAvg.quantitative_erasure` proves, on positive-definite
  marginals as in the source after support restriction, that
  (log 2) F₁₂ ≥ F₁ F₂ + (log 2 − 1/2) Δ₁ Δ₂ / 2, where
  `UniformAvg.gap_formula` identifies Δ = E[x²] − E[x⁴].
  `UniformAvg.equality_gap` forces one gap to vanish at equality.
  `erasure_deficit` gives the main bound even on singular marginals
  by smoothing with vanishing white noise.
* `finite_erasure` separately proves both directions of equality in
  the finite classical case, ignoring zero-mass observations. Strictness
  fails at x = 0 or |x| = 1. A preliminary scalar scan (996,004 pairs
  of nonzero interior values on a 0.002 mesh) found no counterexample;
  it is not a premise.

**Checks and recovery.** Lean 4.33.0, Mathlib
`db584cd6d46c92f209a44c0f1c829460d327499d`. Reproduce from the
repository root (the cache line limits downloads; unrestricted
`lake exe cache get` works with more disk):

```sh
lake exe cache get Mathlib.Analysis.Matrix.Order Mathlib.LinearAlgebra.Matrix.Vec Mathlib.LinearAlgebra.Matrix.Kronecker Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.Abel Mathlib.Tactic.FieldSimp Mathlib.Tactic.Convert Mathlib.Analysis.SpecialFunctions.Log.NegMulLog Mathlib.Analysis.Calculus.Deriv.MeanValue Mathlib.Analysis.Convex.Cone.Extension Mathlib.LinearAlgebra.Basis.VectorSpace Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity Mathlib.Topology.Instances.Matrix Mathlib.Topology.UniformSpace.HeineCantor
lake build
lake env lean FormalResearch/Audit.lean
lake env leanchecker --fresh FormalResearch
python3 scripts/check_imports.py
```

Local checks: build completed (2,939 jobs); all 205 named checks,
including the prior results, used only propext, Classical.choice and
Quot.sound. The direct-import check and prohibited-token scan passed.
Fresh kernel replay exited 0.

Remaining at this checkpoint: the **quantum equality classification**
in §4, not the upper inequality. Recover from the gap implication above:
express the moment gap by positive pencil energies and pass to u = 0
using continuous inverses. The analytic proof does not establish priority
or resolve the lower conjecture. Earlier private development snapshots
had elaboration failures and are superseded by this checkpoint.
