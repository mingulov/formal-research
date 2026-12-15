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
| Binary information combining | #18, ERASURE.md | Lemma checked: quantum pointwise variational comparison |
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

### Scope and recovery

This checkpoint proves the pointwise form of (1) and (3), the key
noncommutative comparison. It is not yet a proof of (2), (4), the full
binary entropy inequality, or the characterization of equality. Next:
justify averaging over u without measurable eigenvector choices, derive
the trace-entropy Hessian, and handle endpoints. No novelty claim.

Lean 4.33.0 / pinned Mathlib. `lake build` completed successfully (2716 jobs). The audit listed 53 named erasure theorems; `pointwise_classicalization` uses `[propext, Classical.choice, Quot.sound]`. Fresh kernel replay and import checking exited 0. The starter proof’s umbrella import is narrowed without changing its statement.

```sh
lake exe cache get Mathlib.Analysis.Matrix.Order Mathlib.LinearAlgebra.Matrix.Vec Mathlib.LinearAlgebra.Matrix.Kronecker Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.Abel
lake build
lake env lean FormalResearch/Audit.lean
lake env leanchecker --fresh FormalResearch
python3 scripts/check_imports.py
```

### Independent entropy continuation (15 Dec 2026)

This branch starts at #6, `6745972bf46fc2cd9010d7a466e761bf5925d710`.
The original pointwise result and its recorded checks above are unchanged.
No unsaved earlier entropy continuation is relied upon.

* `ScalarErasure.lean` → `finite_erasure`: candidate direct proof of §3
  (without the quantitative remainder) and classical §4 for finite side
  systems. Outcome i has mass pᵢ and conditional bias xᵢ; independent
  observations multiply masses and biases. `bitDeficit` is the weighted
  sum of h; with normalized masses this is ln 2 − H(X|R) in nats.
  `IsErasure` permits zero-mass outcomes to have arbitrary legal bias.
  The argument uses a decreasing curvature ratio rather than a series.
  E.g. y = 0 or |y| = 1 gives equality for every x, so strictness cannot
  extend to the boundary. Without independence, perfectly correlated
  conditional biases need not multiply.
* Checks for new modules: pending, not verified. Re-run the commands above
  after `lake exe cache get`. Next: trace-entropy curvature in arbitrary
  dimensions and integrating the one-sided comparison. No quantum
  entropy or equality claim at this checkpoint.

### Curvature infrastructure (development)

* `Averaging` and `UniformCalculus`: candidate positive extension of
  uniform averaging on bounded functions. Positivity is not assumed on
  unbounded tests. All uses of continuity or differentiation through
  the extension require uniform bounds on a compact window.
* `SpectralCoordinates` and `MixedPencil`: candidate trace tangent and
  exact gradient divided difference. They use independent left/right
  eigenbases, including repeated eigenvalues. See `entropy_tangent`
  and `UniformAvg.gradient_delta`.
* Development state: unverified. First scalar-only CI exposed an
  indentation and rational simplification issue; these have been
  revised. Next checkpoint requires the full CI replay.

### Proof assembly (unverified)
`MixedPencil`, `MatrixCalculus`, `AveragedLaw`,
`EntropyRepresentation`, `EntropyTail` and `ConvexTail` target
the trace Hessian, averaging, equation (2), and upper/lower bounds at
infinity under a positive additive shift. The previous run elaborated
the scalar result but did not complete the entire build. Diagnostics on
the averaging submodule and two spectral rewrite steps were addressed.
This is not yet a claim that the full theorem or replay passes.

To keep private CI development runs consolidated, declarations from MixedPencil onward are temporarily grouped in MixedPencil.lean. Split by the corresponding section headers for the review version.
