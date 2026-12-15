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
| Binary information combining | #18, ERASURE.md | Theorem checked: upper bound, equality iff, optimal one-extra-reading and two-noise slack certificates |
| Rényi XOR and reciprocal Petz CNOT | HGT arXiv:2305.02589, V.5, V.6, V.17 | Exact regions m=4,5; same-half and restricted regions m=6; erasure endpoint m=4–7; constructive inclusion all integers m>1 |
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
pinned ERASURE.md above, §§1–4, and [Hirche–Reeb VII.2, (73)](https://arxiv.org/pdf/1706.09752#page=15).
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

**Equality (source §4).** `binary_xor_equality` in
`ErasureEquality.lean` proves that equality holds iff at least one of
the two inputs is an `ErasureExperiment`. Concretely, this means
P = A+C, Q = B+C, with PSD A, B, C on mutually orthogonal supports
(A B = A C = B C = 0), or the analogous condition on R,S. This
is the revealed-zero/revealed-one/fair decomposition, not an
assumption that a prior is unbiased or that all inputs commute.

* `PointLaw.gap` and `UniformAvg.gap_integral` recover the moment
  difference as a continuous integral from centered differences of
  resolvents. Its vanishing forces zero pointwise, including at the
  endpoints. For A = C(M), B = C(D), d = vec D, z = A⁻¹d and
  y = A⁻¹Bz, the two nonnegative energies of z+y at A−B and z−y at
  A+B sum to twice this pointwise gap. `zero_energy_split`,
  `limit_kernel` and `UniformAvg.gap_kernels` take the limit at u = 0
  of explicit continuous vectors from both opposite kernels.
* `ternary_of_kernels` produces a Hermitian observable T with T³ = T,
  M T = D. `QuantumErasure.split` uses its projections
  (T² ± T)/2, I−T² to give the orthogonal sectors. Conversely
  `equality_of_erasure` computes the joint deficit by orthogonal
  additivity and the unnormalized tensor entropy formula.
* `kernel_fill`, `deficit_fill`, `pair_fill`, `rigidity` handle
  singular marginals by adding perfectly erased mass on the kernel.
  This preserves equality **exactly**; continuity of the inequality by
  itself would not suffice to classify its equality cases.

**Further result, not a premise of the notebook proof.** The entropy
penalty can be certified without access to the spectral laws. Pick
arbitrary 0 < t < u < 1 and write F(x) = log 2 − H after flipping
the input bit with probability (1−x)/2. For h as in (2), put

    a = [h(u)t² − h(t)u²]/2,
    b = [h(t)u h′(u) − h(u)t h′(t)]/2,
    W = [h(u)F(t) − h(t)F(u)] / b.

* `ProbePair.lower_optimal` and `ProbePair.upper_optimal` show that
  a,b are the best scalar lower/upper constants bounding
  h(u)h(tx) − h(t)h(ux) by multiples of x²(1−x²). The shifted
  curvature has a single-crossing property for nonnegative shifts
  (see the unrestricted checkpoint below). Both constants are strictly
  positive.
* `FullLift.bracket` proves (a/b) Δ ≤ W ≤ Δ, with Δ the normalized
  moment gap rescaled to the original mass after exact support filling.
  `ProbePair.erasure_test` proves W ≥ 0 and W = 0 iff the original
  input is an erasure. `binary_xor_quantitative` subtracts
  (log 2 − 1/2) W₁ W₂ / (2 log 2) from the original upper bound.
  These two operational statements use literal noisy CQ states and
  no spectral data. Probe pairs may be chosen separately.
* Taking (t,u) = (1/8,1/4) on both inputs retains at least
  (a/b)² ≈ 0.93786 of the **moment correction** (not the whole true
  entropy gap). `scripts/check_probe_constants.py` encloses this
  example by rational arithmetic on the two positive series for h,h′;
  the decimal illustration is independent of the symbolic Lean proof.
  These are exact-entropy results, not guarantees under sampling noise.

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
python3 scripts/check_probe_constants.py  # numerical illustration only
```

Local checks: build completed (2,952 jobs); 317 named checks,
including the prior results, used only propext, Classical.choice and
Quot.sound. The direct-import check and prohibited-token scan passed.
Fresh kernel replay exited 0. Both rational enclosures passed.

The earlier [upper-bound checkpoint](https://github.com/mingulov/formal-research/commit/e1156222c53cb6a373331e5861fbe25a3a2b0ecb)
had 205 named checks, a successful local fresh replay, and
[CI validation of 492 declarations](https://github.com/mingulov/formal-research/actions/runs/49435761545). Earlier
private development snapshots with elaboration failures are superseded.
The finite-dimensional bound, equality and two-noise results require
no omitted lemmas. No assertion about priority, the lower conjecture,
or infinite-dimensional systems follows.

### A sharp certificate with one additional entropy per source

Base: [draft #7, two-probe checkpoint](https://github.com/mingulov/formal-research/commit/0dcb333b0c317ebdc877e8d47f86b7fa8e791ca9).
All original Lean source files at this head were matched byte-for-byte
before extending the branch. This refinement is **not** an assumption or
a claim in [ERASURE §3](https://github.com/mingulov/impwaf/blob/8ae969cc9e3f112bb015583d7bd60d9cd38197e9/research/2026-12-14-crypto-overnight/ERASURE.md).

I rechecked [Hirche–Reeb, p. 15](https://arxiv.org/pdf/1706.09752#page=15)
against the formal statements. The upper erasure bound is **VII.2,
(73)**. The lower quantum Mrs. Gerber problem **VII.1, (72)** is not
proved here. The parity state uses the two product branches for each
XOR value, not a correlated extension. A CQ state with bias p in (81)
maps to P = pρ₀, Q = (1−p)ρ₁. Conversely the traces of arbitrary PSD
branches give those probabilities and a zero-mass branch contributes
nothing. Thus `binary_xor_von_neumann` allows arbitrary priors, does not
require conditional states to commute, and covers all finite dimensions.
`binary_xor_equality` is a classification beyond their BEC example (80).

**Operational statement.** Write L = log 2, h as in (2), and
Fᵢ(t) = L − H(Xᵢ after a bit flip of probability (1−t)/2 | Rᵢ). Thus
Fᵢ = Fᵢ(1) is the original deficit. Choose **any** 0 < t,u < 1 and put

    D(t) = L t² − h(t)
    C(t,u) = max(D(t) h(u), h(t) D(u))
    W₁ = L F₁(t) − h(t) F₁,   W₂ = L F₂(u) − h(u) F₂.

Then C(t,u) > 0, Wᵢ ≥ 0, and

    H(X₁⊕X₂ | R₁R₂) ≤ L − [F₁ F₂ + W₁ W₂ / C(t,u)] / L.

* [`OneNoise.lean`](FormalResearch/Quantum/OneNoise.lean):
  `one_noise_erasure` proves Wᵢ = 0 iff that source is an erasure.
  `binary_xor_one_noise` proves the displayed bound. The two base
  entropies already occur in (73); only **one** further noisy entropy
  is used per input. The earlier probe pair did not require the base
  entropy for its standalone erasure test. Neither test is a statistical
  estimator: near cancellation one needs accurate entropy values.
* [`OneNoiseCoins.lean`](FormalResearch/Quantum/OneNoiseCoins.lean):
  `one_noise_optimal` proves `ValidCap t u c ↔ probeCap t u ≤ c`.
  Here `ValidCap` means W₁W₂ ≤ c [L F₁₂ − F₁F₂] for **every** finite
  CQ pair. This is the best constant for this specified product of
  readings, not an optimality claim over all possible estimators.
  The necessity proof uses ordinary biased coins with a one-dimensional
  side system. No external extremizer or optimizer assumption.

**How the constant arises.** Put G(x,y) = L h(xy) − h(x)h(y).
For x,y in (0,1), compare G(y,x) with G(t,x).

1. If y ≤ t, `kernel_small` gives G(t,x) h(y) ≤ G(y,x) h(t).
   Also G(u,y) ≤ D(u) h(y), by h(uy) ≤ u² h(y).
2. If y ≥ t, `kernel_large` gives G(t,x) D(y) ≤ G(y,x) D(t).
   Now use G(u,y) ≤ h(u) D(y). The first comparison is between
   values of h at different scales. For the second, the identity
   (1−x²) G″(t,x) = D(t) − L x² t²(1−t²)/(1−t²x²) reduces the sign
   test to a difference of two reciprocal affine functions in x².
   Both use `curvature_crossing` on a function vanishing at 0 and 1
   with zero initial derivative. The forbidden crossing would reverse
   the order of the ratios of the two denominators.
3. `kernel_single` extends the resulting product inequality to
   signed closed-unit inputs. `UniformAvg.one_slice` and
   `UniformAvg.one_noise` average twice using the already proved
   entropy comparison (4). `FullLift.one_signal` removes singularities
   without degrading the constant.
4. [`OneNoiseSharp.lean`](FormalResearch/Quantum/OneNoiseSharp.lean):
   if G(t,x)G(u,y) ≤ c G(x,y) on every interior pair, taking second
   derivatives at x = 0 forces D(t)G(u,y) ≤ c D(y) for every y.
   If c < D(t)h(u), the derivative of c D(y)−D(t)G(u,y) becomes
   strictly positive near 1, contradicting nonnegativity and the value
   zero at 1. This gives one term in the maximum. Swap inputs for the
   other term. The limiting argument is encoded using mean value
   theorems, not a floating-point limit.

**Checks and recovery.** Same pinned toolchain and cache commands as
above. Run the build, named audit, fresh replay and import check, then:

```sh
python3 scripts/check_single_probe.py          # Python 3.11+, Decimal
python3 scripts/check_single_probe_matrix.py   # optional NumPy control
```

All 11,525 independent scalar checks passed at 110 decimal digits.
For t = u = 1/2, x = 10⁻⁷, y = 1−10⁻⁷⁰ the product reached about
99.91% of the predicted cap times G(x,y). The second control uses
literal CQ direct sums, not the spectral law: 120 complex matrix pairs
including singular cases gave minimum margin 1.81·10⁻⁵ in L times the
entropy inequality. Another 120 erasure checks had maximum absolute
discrepancy below 10⁻¹⁴. These are diagnostics, not premises.

Local build: 2,956 jobs, 355 named checks using only propext,
Classical.choice and Quot.sound. Direct-import check, prohibited-token
scan and the older rational interval controls passed. Fresh kernel replay exited 0.

### All interior two-noise pairs

Extends [the previous one-noise checkpoint](https://github.com/mingulov/formal-research/commit/400dbe92ad373f95d7e9ea3608eaf1a601546753)
in the same namespace. The original two-noise proof required
2u² ≤ 1. The updated `ProbePair` has **only** 0 < t < u < 1. Both
optimal calibration constants and the operational erasure and slack
theorems now apply to that entire open triangle. The strict endpoint
is important: h′(1) is not finite. The one-extra-reading theorem
above uses a different product and does not take this derivative.

An independent review suggested extending the bounds via positive
series coefficients. Here is a different proof that only uses rational
curvature identities and mean values:

1. For the response minus c x²(1−x²), fix one endpoint of a secant
   of its second derivative as a function of x². Its slope at the
   other endpoint is A/(1−t²x²) − B/(1−u²x²) + 12c, with A,B > 0.
2. Global decrease of the slope was more than needed. For c ≥ 0, as
   soon as this expression is nonpositive the second fraction must be
   at least the first. Its increase then strictly exceeds that of the
   first fraction. Hence the slope is strictly negative subsequently
   (`ProbePair.frac_falls`, `ProbePair.secant_sign`). The earlier,
   stronger `coeff_order` and `secants` lemmas retain their smallness
   assumption explicitly and are no longer used for the calibration.
3. At c = a the zero-end curvature vanishes. Two mean-value crossings
   would contradict the slope sign rule. For c ≥ max(b,0) the final
   velocity is nonnegative, so any upper violation forces three
   alternating curvature signs, again impossible (`upper_for`).
   If b ≤ a, applying both at c = a gives a contradiction. Thus
   0 < a < b (`lower_lt_upper`). The same endpoint arguments prove
   optimality on the full domain.

Reproduction: the pinned commands above, then
`python3 scripts/check_wide_probes.py`. At 130 decimal digits this
separate test passed 3,780 strict brackets; 15 of its 36 probe pairs
violate the old coefficient ordering, e.g. (0.9999, 0.99999).
The older rational controls were also rerun. Local build: 2,956 jobs,
359 named checks, only propext, Classical.choice and Quot.sound.
Direct imports and prohibited-token scan passed. Fresh kernel replay passed.

## Sandwiched Rényi information combining at orders four, five, six and seven

Independent extension stacked on [#7, 19d2d3d](https://github.com/mingulov/formal-research/commit/19d2d3df57bd0317186a7a553dae7836feca870b).
This is a different entropy, not part of the private von Neumann
notebook. Namespace `FormalResearch.Quantum.Renyi`. **Status: theorem
checked** for the BEC upper bound, with exact equality classification,
at orders four, five, six and seven. No claim about other
orders, the companion BSC/PSC lower bound or priority.

### Exact correspondence

[Hirche, Guan and Tomamichel, arXiv:2305.02589v1](https://arxiv.org/abs/2305.02589),
[pp. 4–5, (IV.1), (V.3), (V.6)](https://arxiv.org/pdf/2305.02589#page=4)
and [p. 7, Conjecture V.6, (V.16)](https://arxiv.org/pdf/2305.02589#page=7).
This is the **sandwiched down-arrow** entropy, with the actual marginal
and no optimization over conditioning states. Use nats. The paper's
(V.16) lacks enclosing parentheses after log; the final δ is taken
**inside** the logarithm, as required by the explicit (V.13) and
erasure equality. Leaving it outside would not even give equality
when one input is fully erased.

* [`hgt_V6_four`](FormalResearch/Quantum/QuarticBEC.lean) starts
  with four arbitrary finite-dimensional normalized complex PSD
  matrices. Each bit is equiprobable as in (V.3), and the inputs
  are independent. If H₁,H₂ are their conditional entropies,
  a = exp(−3H₁), b = exp(−3H₂), then

      H₄(X₁⊕X₂ | B₁B₂) ≤ −(1/3) log((1/8−a)(1/8−b)/(1−1/8)+1/8).

  `binary_xor_four` proves this also with any priors, and proves
  positivity and normalization of the parity state. In the general
  statement P,Q ≥ 0 are the subnormalized branches with Tr(P+Q) = 1.
  The same applies to R,S. The parity blocks are P⊗R+Q⊗S and
  P⊗S+Q⊗R. No commutation or full-rank hypothesis occurs.
* [`k` and `entropy`](FormalResearch/Quantum/RenyiCQ.lean) are the
  literal block-state formulas. For T = diag(P,Q), M = P+Q,
  Z = M^(−3/8) on its support, W = diag(Z,Z), use
  K = Tr((WTW)⁴) and H = −log(K)/3. Traces in Lean take their real
  part. `k_blocks` computes the two diagonal contributions,
  `k_four_leading` proves K ≥ 1/8 and `scalar_eq` gives exp(−3H) = K.
  The constants are 2^(1−α) = 1/8 and 1−δ = 7/8.
* [`value_tensor`, `sandwich_scale`](FormalResearch/Quantum/RenyiPower.lean)
  use finite spectral calculus; negative powers are zero at zero.
  The former proves exact tensor factorization for every real power,
  the latter (ZMZ)^m = M for integer m ≥ 1 with the appropriate
  power (1−m)/(2m). In particular zero eigenvalues are handled
  directly, not by inserting a positive spectral cutoff in the proof.

### Proof map and exact remainder

Put A = ZMZ and B = Z(P−Q)Z. Thus Tr(A⁴) = 1 and A±B ≥ 0.
The two matrices for the parity state are A₁⊗A₂ and B₁⊗B₂, by
`coordinates_xor`. Three real moments suffice:

    u = Tr(A²B²),   v = Tr(ABAB),   w = Tr(B⁴),
    8K − 1 = 4u + 2v + w,      u ≥ v ≥ w ≥ 0.

[`fourth_expand` and `fourth_k`](FormalResearch/Quantum/QuarticMoments.lean)
retain both cyclic classes with two B's. Replacing v by u would be
wrong for noncommuting states. `first_gap` computes 2(u−v) as the
squared Frobenius norm of AB−BA. For `second_gap`, write A+B = U*U and
A−B = V*V (* denotes adjoint). Then v−w is the squared Frobenius norm
of UBV*. All three trace moments multiply individually. Consequently
[`quartic_gap`](FormalResearch/Quantum/QuarticProduct.lean) gives

    56 · (K₁₂ − [(1/8−K₁)(1/8−K₂)/(1−1/8)+1/8])
      = 8(u₁−v₁)(u₂−v₂) + 4(u₁−w₁)(u₂−w₂) + 2(v₁−w₁)(v₂−w₂).

The middle summand already proves strictness unless u = w in at
least one input (`Sorted.gap_zero`). The order reverses when dividing
the logarithm by −3.

**Compatibility and prior work.** This uses #7’s CQ block and XOR
definitions and pinned Mathlib 4.33.0, unchanged. The earlier Physlib
review above concerns the von Neumann case. [QuAIR/Lean-QIT](https://github.com/QuAIR/Lean-QIT)
advertises Rényi quantities but targets Lean 4.34.0 on main. The
[trureturing order-three result](https://www.trureturing.org/research/hirche-guan-tomamichel-2023-renyi-order-three-equality/)
is about the special equality case at α = 3. No external
formalization or computational assumption is imported.

**Reproduction.** Reuse the pinned cache recipe for #7 above.

```sh
lake build
lake env lean FormalResearch/Audit.lean
lake env leanchecker --fresh FormalResearch
python3 scripts/check_imports.py
OPENBLAS_NUM_THREADS=1 python3 scripts/check_renyi_four.py
```

Local build: 2,961 jobs. All 400 named checks used only propext,
Classical.choice and Quot.sound; direct imports and prohibited-token
scan passed. Fresh kernel replay passed.

The optional NumPy control independently diagonalizes the directly
constructed parity block. For 300 complex pairs including biased and
singular inputs the smallest K slack was 5.44·10⁻⁷; for 300 erasure
pairs the largest absolute slack was 6.67·10⁻¹⁵ or less. The largest
absolute remainder discrepancy was under 1.14·10⁻¹⁴. Replacing the
mixed cyclic word by its commuting surrogate failed by about 0.00268.
The control’s numerical eigenvalue threshold is not a Lean premise.

### Fifth-order extension and exact equality for both orders

Same source and hypotheses as above, now also at α = 5. The bit
branches need not commute. With a = exp(−4H₁), b = exp(−4H₂),
[`hgt_V6_five`](FormalResearch/Quantum/FifthBEC.lean) gives

    H₅(X₁⊕X₂ | B₁B₂) ≤ −(1/4) log((1/16−a)(1/16−b)/(1−1/16)+1/16).

`binary_xor_five` keeps arbitrary priors. Put Z = M^(−2/5),
A = ZMZ, B = Z(P−Q)Z, now Tr(A⁵) = 1. The identities
[`fifth_k`](FormalResearch/Quantum/FifthMoments.lean),
[`xy_gap` and `yz_gap`](FormalResearch/Quantum/FifthOrder.lean)
give, with * denoting adjoint,

    x = Tr(A³B²),   y = Tr(A²BAB),   z = Tr(AB⁴),
    16K − 1 = 5(x+y+z),        x ≥ y ≥ z ≥ 0,
    x−y = Tr(X*AX),             X = AB−BA,
    2(y−z) = Tr(R*(A+B)R) + Tr(S*(A−B)S),   R,S = B² ∓ BA.

[`fifth_gap`](FormalResearch/Quantum/FifthProduct.lean) identifies
the K discrepancy from the erasure expression exactly as 5/48 times

    (x₁−y₁)(x₂−y₂) + (x₁−z₁)(x₂−z₂) + (y₁−z₁)(y₂−z₂).

**Equality is completely classified in the original variables.**
[`erasure_four_iff`](FormalResearch/Quantum/QuarticEquality.lean)
and [`erasure_five_iff`](FormalResearch/Quantum/FifthBEC.lean)
both give equality iff one of the inputs is an erasure experiment:
its subnormalized branches split as P = U+C and Q = V+C for
pairwise orthogonal PSD U,V,C. Either private sector, or the common
sector, may vanish.

At both orders, vanishing of the extreme moment gap forces AB = BA
and B³ = A²B. The first-order commutator condition at order five
needs care: Tr(X*AX) = 0 only directly gives AX = 0. Antisymmetry
gives XA = 0, and cyclicity now gives Tr(X*X) = 0. The remaining
Gram equality gives (A+B)B(A−B) = 0. For the converse and the
passage to original variables, [`to_ternary`, `undo` and
`total_recover`](FormalResearch/Quantum/RenyiSupport.lean) use
a spectral generalized inverse; `to_original` works at any positive
integer order once the two polynomial conditions are known.
This step would not be justified by cancelling a potentially
singular matrix.

**Recovery.** Run the same full commands as above plus
`OPENBLAS_NUM_THREADS=1 python3 -B scripts/check_renyi_five.py`.
Cumulative local build: 2,967 jobs, 454 named checks under the same
three-axiom allowlist. Imports and prohibited-token scan passed.
Fresh kernel replay passed.
The additional finite control passed 300 complex non-erasure pairs
(minimum K slack 8.67·10⁻⁷), 300 erasure pairs (largest absolute slack
under 9.44·10⁻¹⁵), both weighted Gram identities and the remainder
(maximum error below 1.06·10⁻¹⁴). A substitution of AAABB for AABAB
failed by about 0.00431. These figures are checks, not premises.

### Order six: a different argument

[`hgt_V6_six`](FormalResearch/Quantum/SixthBEC.lean) gives, with
a = exp(−5H₁), b = exp(−5H₂), the same hypotheses as at order four,

    H₆(X₁⊕X₂ | B₁B₂) ≤ −(1/5) log((1/32−a)(1/32−b)/(1−1/32)+1/32).

`binary_xor_six` allows arbitrary priors; `erasure_six_iff`
has the same sharp equality condition as at orders four and five.
Here Z = M^(−5/12), A = ZMZ, B = Z(P−Q)Z, Tr(A⁶) = 1.
For the following list, a word denotes the trace of the product:

    (u,v,w,x,y,z,q) = (AAAABB, AAABAB, AABAAB, AABBBB, ABABBB, ABBABB, BBBBBB).
    d = (6,6,3,6,6,3,1),     S = d·(u,v,w,x,y,z,q) = 32K−1.

Every word has its reverse as a cyclic translate, so each trace is
real. [`sixth_k` and `six_tensor`](FormalResearch/Quantum/SixthMoments.lean)
check the multiplicities and the coordinatewise tensor product.

**Why not sort the seven words?** Even in 2×2 there is no universal
order. For A = diag(2,4) and B off-diagonal with entries 2, the
differences (w−x,y−z) are (192,−64). For A = diag(5,10) and
off-diagonal entries 7, they are (−55125,−60025). For A = diag(4,6)
and B with diagonal 2 and off-diagonal 1, they are (5228,12).
These are unnormalized. Each A±B is PSD. Scale both A,B by
Tr(A⁶)^(−1/6), preserving signs; the resulting coordinates come
from P,Q = A^(5/2)(A±B)A^(5/2)/2. These examples refute only the
common-order shortcut.

**Positive change of basis.** Instead subtract the constant moment
direction and choose the following six differences:

    g = (z−q, u−2x+q, u−2v+w, x−2y+z, v+w−y−z, v−w+y−z).

They are nonnegative by direct [Gram identities](FormalResearch/Quantum/SixthGram.lean).
In positions 2–4 the squares are those of AAB−BBB, AAB−ABA,
ABB−BAB. In positions 1,5,6 the cross terms are
Tr(X* H X K), with X = BB, AB+BA, AB−BA respectively. Average over
the two signs H = A±B, using K = A∓B for the first two and K = H
for the last one. The second and third squares together detect
B³ = A²B and AB = BA, hence erasure. In particular
5(u−q) = (6,1,4,2,2,6)·g. The lower bound S ≥ 0 is **separate**:
the g-coefficient of the second square in S is negative. Use the
square of ABB+BAB to handle y instead; see
[`Cone.nonneg` and `Cone.rigid`](FormalResearch/Quantum/SixthOrder.lean).

[`six_identity` and `sixth_gap`](FormalResearch/Quantum/SixthProduct.lean)
are exact. For Δ the K discrepancy from the erasure expression,

    24800 Δ = 25 (31 S₁₂ − S₁ S₂)
            = 150 (u₁−q₁)(u₂−q₂) + g₁ᵀ C g₂.

The subscripts on g here select the two inputs. The 6×6 integer
matrix C in [`sixResidual`](FormalResearch/Quantum/SixthCovariance.lean)
is strictly positive entrywise. The proof checks an exact ring
identity and nonnegativity in Lean. No search program or floating-
point result is a dependency.

**Recovery.** Same build and audit commands as above plus
`OPENBLAS_NUM_THREADS=1 python3 -B scripts/check_renyi_six.py`.
Cumulative local build: 2,974 jobs and 513 named checks, only
propext, Classical.choice and Quot.sound. Imports and prohibited-
token scan passed. Fresh kernel replay passed.
The finite control checks C by independent integer multiplication
and the three order reversals above. A direct spectral entropy
calculation on 300 complex pairs gave minimum K slack 9.71·10⁻⁷;
300 erasure cases had maximum absolute slack below 1.27·10⁻¹⁴.
The observed absolute remainder discrepancy was below 1.73·10⁻¹⁴.
These are not proofs of any further orders.

### Order seven: controlling a genuinely complex trace

At α = 7, a = exp(−6H₁), b = exp(−6H₂), the same assumptions and
[`hgt_V6_seven`](FormalResearch/Quantum/SeventhBEC.lean) give

    H₇(X₁⊕X₂ | B₁B₂) ≤ −(1/6) log((1/64−a)(1/64−b)/(1−1/64)+1/64).

`binary_xor_seven` allows arbitrary priors; `erasure_seven_iff`
gives the same erasure criterion. Z = M^(−3/7), A = ZMZ, B = Z(P−Q)Z,
Tr(A⁷) = 1. Now there are nine nonconstant even-parity cyclic words,
each of multiplicity seven. Use the real parts

    (a,b,c,d,e,f,g,h) = Re Tr(AAAAABB, AAAABAB, AAABAAB, AAABBBB,
                              AABABBB, AABBABB, ABABABB, ABBBBBB),
    S = a+b+c+d+2e+f+g+h,   64K = 1+7S.

The a,b on this line are local coordinates. The missing word AABBBAB
is the conjugate of AABABBB under trace. Putting j = Im Tr(AABABBB),
the contribution of this pair to the parity S is **2(e₁e₂−j₁j₂)**;
see [`seven_tensor`](FormalResearch/Quantum/SeventhTensor.lean)
and [`seventh_k`](FormalResearch/Quantum/SeventhExpansion.lean).

A control against discarding that term: A = diag(4,5,6), B with
rows (1,1,i), (1,0,1), (−i,1,0). Both A±B are positive definite
by strict diagonal dominance. The unnormalized trace is 2990+2i;
replacing its real tensor square by 2990² is wrong by four, even
before the factor two. A common positive scaling normalizes Tr A⁷.

**Certificate.** Put r = (a−2b+c, b−c, d−2e+g, d−f, b−2d+f, f−g, g−h).
Each coordinate is a nonnegative weighted Gram expression
([`r_one` through `r_seven`](FormalResearch/Quantum/SeventhGram.lean)).
Set z = b−2e+h, U = BBB−ABA, V = BAA−ABA. Crucially,

    z ± 4j = Tr[(U ± iV)* A (U ± iV)] ≥ 0.

[`chiral_bound`](FormalResearch/Quantum/SeventhPhase.lean)
keeps both signs. With i indexing the input, denote rᵢ's first plus
last coordinate by tᵢ. Then [`seven_identity`, `seventh_gap`](FormalResearch/Quantum/SeventhProduct.lean)
give the K discrepancy Δ exactly:

    (9216/7) Δ = 16(9S₁₂−S₁S₂)
                = 16t₁t₂ + r₁ᵀ C r₂
                  + 9[(z₁+4j₁)(z₂−4j₂) + (z₁−4j₁)(z₂+4j₂)].

The integer C in [`sevenResidual`](FormalResearch/Quantum/SeventhCovariance.lean)
is entrywise nonnegative. Crossing **opposite** signs supplies the
correct negative imaginary product. Finally, [`span_seven_cubic`](FormalResearch/Quantum/SeventhRigidity.lean)
recovers the two polynomial conditions from t = 0 without cancelling
A or B. This proves sharpness and rigidity despite the loss of a
real-word model.

**Reproduction.** Same full build, audit, replay, imports and previous
controls, plus `OPENBLAS_NUM_THREADS=1 python3 -B scripts/check_renyi_seven.py`.
Cumulative local build: 2,984 jobs, 616 named three-axiom checks.
Imports and prohibited-token scan passed. Fresh kernel replay passed.
The independent integer matrix check, complex counter-control above,
and 300 complex + 300 erasure cases passed. Minimum non-erasure slack
9.48·10⁻⁷; maximum absolute erasure slack below 1.60·10⁻¹⁴; maximum
absolute remainder discrepancy below 1.87·10⁻¹⁴. Both phase signs
were checked separately. No statement about noninteger or higher
orders follows from these checks.

## Order-four BSC/PSC lower bound (private stack on #10)

**Source and scope.** [Hirche, Guan & Tomamichel,
arXiv:2305.02589v1, Conjecture V.5, (V.15)](https://arxiv.org/pdf/2305.02589v1#page=7).
This is a different inequality from V.6 above. Use exactly the same
(IV.1) sandwiched down-arrow conditional entropy, the two states of
(V.3) and their independent XOR (V.6), as formalized on base #10
`36446069f02994536e05ccf771ed7612a0af84ad`. No extra library,
toolchain, faithful-state, equal-dimension or commutation assumptions.
The upper-bound proof on #10 supplies the block and trace identities,
not the lower bound. No claim for general α, prior art priority or
the von Neumann lower bound (Hirche–Reeb VII.1).

**Result.** In namespace `FormalResearch.Quantum.Renyi.Lower`,
[`hgt_V5_four`](FormalResearch/Quantum/LowerHGT.lean) starts at
four complex positive semidefinite matrices, each of trace one,
weighted by 1/2 for the respective bits. Let H,G be their input
conditional entropies and Z the XOR entropy in nats. Write L = log 2,
b(r) = −log(r⁴+(1−r)⁴)/3 and r∗s = r(1−s)+(1−r)s. Then

    H+G ≤ L  →  Z ≥ b(b⁻¹(H)∗b⁻¹(G)),
    H+G ≥ L  →  Z ≥ H+G−L+b(b⁻¹(L−H)∗b⁻¹(L−G)).

Both tests include equality. [`inv_bin` and `bin_inv`](FormalResearch/Quantum/LowerEntropy.lean)
prove the inverse on [0,1/2] and [0,L], respectively.
`arbitrary_priors` permits subnormalized PSD blocks of arbitrary
individual traces summing to one, including zero. `input_range`
verifies that the entropy arguments are in [0,L].

### Proof map

1. Retain the order-four matrices A,B and u,v,w above. Set
   p = 8K = 1+4u+2v+w, d = u−v, e = v−w. The ordered words give
   d,e ≥ 0. What makes this lower bound work is a stronger inequality:

       2u² + u(u−v) ≤ 2 Tr(A⁴) w.

   [`strengthened_moment`](FormalResearch/Quantum/LowerMixed.lean)
   takes C = |B|, s = Tr A³C, t = Tr AC³, and combines
   s² ≤ Tr(A⁴)u, u² ≤ st, 2t² ≤ (u+v)w. The last is Cauchy–Schwarz
   for AB+BA against BC. This step only requires A PSD and B Hermitian.
2. With Tr(A⁴) = 1 the inequality says 2U²+Ud ≤ 2(U−d−e) for
   U=(p−1+3d+e)/7. It also holds with

       (p,d,e) ↦ (8/p, 2e/p, 4d/p).

   This is proved, not assumed as a channel duality theorem.
   For X=√(A+B), Y=√(A−B), use block diagonal (A+B,A−B) and
   the off-diagonal blocks XY,YX, then expand the four traces.
   See [LowerBlock](FormalResearch/Quantum/LowerBlock.lean) and
   [`Feasible`](FormalResearch/Quantum/LowerCoordinates.lean).
3. Write h(x)=1+6x+x²=p, h(y)=8/p with x,y∈[0,1].
   Put E(x)=x(1−x), F(x)=(6+x)(7+x), a=4F(x)/(3pF(y)),
   c the swapped ratio. These are endpoint-safe, ac=2/9 and a
   decreases as x increases ([LowerCalibration](FormalResearch/Quantum/LowerCalibration.lean)).
   [LowerTangent](FormalResearch/Quantum/LowerTangent.lean) first gives
   e+(8+19x)d/(12+4x) ≤ E(x). Put R=2d/3 and
   C(c)=1+z/2−z²/40, z=9c/2−1. Relaxing the slope and applying the
   swapped bound produces two lines

       e+C(c)R ≤ E(x),     R+(2/9)C(a)e ≤ a E(x).

4. These regions nest as a increases. For p₁p₂ ≥ 8, enlarge the
   second region to the swapped ratios of the first. On normalizing
   X=R/a, Y=e, the lines have coefficients (44+38a−9c)/80 and
   its swap. [`Poly.product`](FormalResearch/Quantum/LowerPolygon.lean)
   proves X₁X₂+Y₁Y₂+aX₁Y₂+cY₁X₂ ≤ E(x₁)E(x₂) by polygon support;
   `RatioPair.corner` handles the two interior corners algebraically.
   There is no numerical optimization in the proof.
5. The [exact XOR identity](FormalResearch/Quantum/LowerBounds.lean) is

       7(p₁₂−1) = (p₁−1)(p₂−1) + D,
       D = 12d₁d₂ + 4(d₁e₂+e₁d₂) + 6e₁e₂.

   Step 4 gives D ≤ 6E(x₁)E(x₂), or p₁₂ ≤ h(x₁x₂). For p₁p₂ ≤ 8
   apply the first comparison to the swapped triples to obtain
   p₁₂ ≤ p₁p₂ h(y₁y₂)/8. [LowerSector](FormalResearch/Quantum/LowerSector.lean)
   contains both arguments. Taking −log(p/8)/3 reverses the order.

### Verification and recovery

At the draft head, using the existing pins, run

```sh
lake build
lake env lean FormalResearch/Audit.lean
lake env leanchecker --fresh FormalResearch
python3 scripts/check_imports.py
OPENBLAS_NUM_THREADS=1 python3 -B scripts/check_lower_four.py
```

Local build: 2,995 jobs and 705 named checks, only propext,
Classical.choice and Quot.sound. Imports and prohibited-token scan
passed. Fresh kernel replay passed. The independent NumPy control uses direct spectral
entropies and monotone inversion, not the proof's closed inverse.
It tested 320 BSC-branch and 80 PSC-branch random pairs, then 153
equality pairs in each family (max error below 9·10⁻¹⁶). Substituting
the *wrong* branch violated the bound by about 0.00316 nats.

Two discarded shortcuts: the weaker u² ≤ w and its dual alone admit
the spurious point p=√8, d=0.088, e=0.124. This is not a quantum
counterexample. Also, a numerical eigenvalue cutoff on a strictly
positive pure-channel tensor marginal lost 0.000876 nats; this
control now treats the known positive diagonal exactly in the power
step. Neither numerical tolerances nor a rank cutoff enter Lean.
The initial numerical equality checks have since been replaced by the universal
Lean results below.

### Sharp minimum and all equality cases at order four

[`hgt_V5_four_minimum`](FormalResearch/Quantum/LowerSharp.lean)
quantifies over **every** pair H,G∈[0,log 2]. It constructs fair
normalized complex branches on two-dimensional side registers
with the two specified input entropies and exact equality in (V.15),
then proves that no finite competitors, even with arbitrary priors,
give smaller XOR entropy. No limiting construction is needed.
`sharp_low` and `sharp_high` include the seam in both families.

* For H+G ≤ L, use [two diagonal binary symmetric channels](FormalResearch/Quantum/LowerBSC.lean).
  The normalized branches are diag(1−r,r), diag(r,1−r) with r=b⁻¹(H)
  or b⁻¹(G).
* For H+G ≥ L, [use two pure-state channels](FormalResearch/Quantum/LowerPSC.lean).
  For the first take r=b⁻¹(L−H), a=c(1−r), b₀=cr,
  c=((1−r)⁴+r⁴)^(−1/4), and the projectors onto (a²,±b₀²).
  For the second replace H by G. The use of the complementary
  entropy here is essential. [`psc_coordinates`](FormalResearch/Quantum/LowerPureState.lean)
  checks the spectral scaling, including zero eigenvalues. The
  total A=diag(a,b₀), contrast B with off-diagonal entries t,
  t²=ab₀, give p=(a+b₀)⁴, d=ab₀(a−b₀)², e=0.

**Rigidity.** [`matrix_rigidity`](FormalResearch/Quantum/LowerTests.lean)
is an iff for the general arbitrary-prior statement. Write
`Balanced(C,T,x)` for [C,T]=0 and T²=x C². For each input use its
subnormalized PSD blocks P,Q, A and B as in the quartic upper
bound, h(x)=p and h(y)=8/p on [0,1]. Define

    ClassicalShape = Balanced(P+Q, P−Q, x)
    DualShape      = Balanced(diag(A+B,A−B), off(UV,VU), y)
    U=√(A+B), V=√(A−B).

Equality holds exactly in the union of:

1. One input entropy is 0 or log 2, the other arbitrary.
2. H+G ≤ log 2 and **both** inputs satisfy ClassicalShape.
3. H+G ≥ log 2 and **both** inputs satisfy DualShape.

At the seam the union matters. Mixing the two families across
inputs is not in general tight. The shape tests allow, for example,
direct sums of rotated copies, not just the exhibited qubits. No
claim of a unique representation by channels or of a canonical
decomposition into pure sectors is needed.

[Strict support](FormalResearch/Quantum/LowerAxes.lean) rules out
a positive-width maximizer off both axes. With both widths positive,
[axis saturation](FormalResearch/Quantum/LowerProfiles.lean)
eliminates mixed axes and forces a product threshold for the
opposite family. The direct profiles are d=0, e=E(x) and e=0,
4d=pE(y), respectively. [`exact_iff`](FormalResearch/Quantum/LowerExact.lean)
works in the actual entropy variables. The [matrix conversion](FormalResearch/Quantum/LowerBalanced.lean)
uses the two Gram squares for the commutator and for T²−x C²;
support recovery transports the first test back to P,Q. The second
test follows by the same algebra on the block dual.

**Recovery.** Same checks as above plus
`OPENBLAS_NUM_THREADS=1 python3 -B scripts/check_lower_shapes.py`.
Cumulative local build: 3,006 jobs, 774 named standard-only axiom
checks. Imports and prohibited-token scan passed. Fresh kernel replay passed. The
additional independent test used 1,024 ordered pairs of ordinary,
rotated, direct-sum, unequal-prior, endpoint and perturbed sources.
It predicted 189 equality cases (maximum absolute error 2.10·10⁻¹¹)
and 835 strict ones (minimum slack 4.04·10⁻⁶). Three separate
mixed-family seam controls had minimum slack 0.001759 nats.

### Order five: a circle gives both branches

The same [V.5 (V.15)](https://arxiv.org/pdf/2305.02589v1#page=7)
applies with b(r)=−log(r⁵+(1−r)⁵)/4 and **all three**
conditional entropies now at order five. In namespace
`FormalResearch.Quantum.Renyi.Lower.Five`, see
[`hgt_V5_five` and `arbitrary_priors`](FormalResearch/Quantum/LowerFiveHGT.lean)
for fair and arbitrary priors. Their assumptions on the matrices
are exactly as above. [`inv_bin` and `bin_inv`](FormalResearch/Quantum/LowerFiveEntropy.lean)
again verify the inverse in both directions. No inference to
intermediate real orders or larger integers is intended.

**Proof.** Set p=16K=1+5(U+V+W), with order-five weighted coordinates
U,V,W the real traces of AAABB, AABAB, ABBBB respectively. Put
d=U−V, e=V−W. The upper-bound argument gives U≥V≥W≥0.
This time the plain Gram estimate U²≤W and its dual suffice.
[`endpoint_cs`](FormalResearch/Quantum/LowerFiveDual.lean)
uses the inner product weighted by A. The same block construction
now exchanges the two gaps with equal scale factors:

    (p,d,e) ↦ (16/p, 4e/p, 4d/p).

This follows by [trace expansion](FormalResearch/Quantum/LowerFiveExpand.lean)
before [normalization](FormalResearch/Quantum/LowerFiveCoordinates.lean).
The variables U=(p−1+10d+5e)/15 and W=U−d−e fix the two scalar
quadratic constraints in the direct and swapped pictures.

Write h(x)=1+10x+5x²=p, h(y)=16/p, c(x)=1/(1+x).
The [duality curve](FormalResearch/Quantum/LowerFiveCircle.lean)
is now a circle:

    c(x)²+c(y)² = 5/4,      1/2 ≤ c(x),c(y) ≤ 1.

Define F(u)=(1+u)(1+2u), a=F(c(x))/(2F(c(y))), b the swapped ratio.
Then ab=1/4, p E(y)=8a E(x), and a decreases in x. Set R=d/2.
The quadratic bound gives e+(2−3c(x)/2)d ≤ E(x). Replace the
coefficient to obtain

    e+(1/2+2b)R ≤ E(x),      R+(1/2+2a)e/4 ≤ a E(x).

The [slack in the slope comparison](FormalResearch/Quantum/LowerFiveTangent.lean)
is a positive multiple of 2c(x)c(y)−1, strictly positive away
from the endpoints. Just as at order four, enlarge the second
sector to the dual ratios when p₁p₂ ≥ 16. In normalized coordinates
X=R/a, Y=e, the lines have slopes (1+a)/2 and (1+b)/2. Their
[product estimate](FormalResearch/Quantum/LowerFivePoly.lean)
requires only multiplying four linear inequalities by nonnegative
coordinates and adding a nonnegative product of unused margins.

For the total XOR price the [exact identity](FormalResearch/Quantum/LowerFiveBounds.lean) is

    15(p₁₂−1)=(p₁−1)(p₂−1)+25D,
    D=2d₁d₂+d₁e₂+e₁d₂+2e₁e₂.

The product bound D ≤ 2E(x₁)E(x₂) gives p₁₂ ≤ h(x₁x₂).
For p₁p₂ ≤ 16, the [swapped bound](FormalResearch/Quantum/LowerFiveSector.lean)
is p₁₂ ≤ p₁p₂ h(y₁y₂)/16. As before, −log(p/16)/4 reverses both
inequalities. [`exact_iff`](FormalResearch/Quantum/LowerFiveExact.lean)
proves that equality is equivalent to one endpoint input, both
d=0 and e=E(x) on the low branch, or both e=0 and 4d=p E(y) on
the high branch. The two conditions at the seam are alternatives,
not a requirement that each input meet both tests.

**Recovery.** Same build, audit, replay, imports and previous
controls, plus `OPENBLAS_NUM_THREADS=1 python3 -B scripts/check_lower_five.py`.
Cumulative local build: 3,020 jobs and 872 named standard-only
axiom checks. Imports and prohibited-token scan passed. Fresh kernel replay passed.
The independent spectral control checked 400 random pairs across
both branches and 161 tight examples per family, with maximum
absolute equality error below 1.01·10⁻¹⁵. Substituting the wrong
branch failed by about 0.00644 nats.

### Attainment and matrix tests at order five

[`Five.hgt_V5_five_minimum`](FormalResearch/Quantum/LowerFiveSharp.lean)
now constructs an actual minimum at every prescribed pair of fifth-order
entropies in [0,L]. It is attained with fair qubit branches and still
optimal against arbitrary priors and arbitrary finite quantum dimensions.
[`Five.matrix_rigidity`](FormalResearch/Quantum/LowerFiveTests.lean) gives
exactly the same union of endpoint, classical and dual matrix tests as
at order four, using A=M^(1/5), B=M^(−2/5)(P−Q)M^(−2/5), x=h⁻¹(p),
y=h⁻¹(16/p) and h(x)=1+10x+5x². The classical test still uses P±Q
directly.

* [`Five.balanced_iff`](FormalResearch/Quantum/LowerFiveBalanced.lean)
  extracts the two matrix equations from the weighted Gram squares.
  Vanishing of the second square initially gives only A T=0 for
  T=B²−x A². Since A±B are PSD, B T=0 as well. Hence T²=0 and T=0
  by Hermiticity. No inverse at zero is used. `dual_signs` exhibits
  each signed block dual as a Gram matrix.
* [The classical witnesses](FormalResearch/Quantum/LowerFiveBSC.lean)
  are the same diagonal probabilities, now chosen using the order-five
  inverse. [The pure witnesses](FormalResearch/Quantum/LowerFivePSC.lean)
  use r=b⁻¹(L−H), a=c(1−r), d=cr,
  c=((1−r)⁵+r⁵)^(−1/5), and projectors on (√(a⁵),±√(d⁵)).
  [`Five.psc_coordinates`](FormalResearch/Quantum/LowerFivePureState.lean)
  checks the spectral scaling, giving price (a+d)⁵ and first trace gap
  ad(a+d)(a−d)², with second gap zero.

**Recovery.** Run the same full checks plus
`OPENBLAS_NUM_THREADS=1 python3 -B scripts/check_lower_five_shapes.py --high-precision`
(NumPy; mpmath only for this optional high-precision diagnostic).
Cumulative local build: 3,026 jobs, 904 named standard-only axiom
checks. Imports and prohibited-token scan passed. Fresh kernel replay passed.

**Numerical conditioning.** The 1,024 ordered shape controls gave
211 equality cases (maximum absolute error 1.16·10⁻¹¹) and 813 strict
ones (minimum slack 6.91·10⁻⁵). The direct floating-point eigensolve
on a rotated pure-state direct sum at r=0.11 returned an apparent
−1.52·10⁻⁹ nat violation on the joint 16-dimensional marginal.
The marginal's tensor eigenvalues become very small. Applying the
two spectral normalizers separately and then calculating the full
joint output reduced the discrepancy to −1.15·10⁻¹¹. Rebuilding the
intended exact family and reorthogonalizing its rotations at 55 digits
before a direct joint eigensolve gave a discrepancy below 10⁻⁴⁸.
This is a conditioning control, not a proof or a counterexample.

## Order six: exact mixed-input minimum over the whole entropy square

**Scope change.** The proof below needs one commuting pair of
branches, on either side. The other input may be arbitrary and
noncommuting. This does **not** solve (V.15) at order six for two
arbitrary quantum inputs. Both preceding orders need no such assumption.

* [`Six.hgt_V5_six_mixed`](FormalResearch/Quantum/LowerSixHGT.lean)
  gives both inclusive branches of (V.15) under this hypothesis.
  The stronger `direct_entropy` gives the BSC expression even when
  H+G > log 2, and allows arbitrary priors.
* [`Six.hgt_V5_six_mixed_minimum`](FormalResearch/Quantum/LowerSixSharp.lean)
  realizes that exact stronger minimum with two fair diagonal qubit
  inputs at every H,G in [0,log 2]. The comparison class includes
  **all** finite-dimensional competitors with at least one commuting
  pair, not just qubits or diagonal pairs.
* [`Six.matrix_rigidity`](FormalResearch/Quantum/LowerSixExact.lean)
  characterizes equality in the stronger expression: at least one
  input has endpoint entropy, or both are symmetric. Symmetry means
  M=P+Q and D=P−Q commute and D²=t M², with t the squared bias of
  the order-six binary channel of the same entropy.

**Prior-art boundary.** For the direct inequality alone there is
also a paper route: [Heinävaara, Theorem 1.4 and Lemma 1.6](https://arxiv.org/pdf/2310.03227#page=2)
represent the positive pencil A±sB by a scalar pair a≥|b|
with the same sixth powers under integration. Weight by 42a⁶
and use the law of b/a, discarding a=0. When the partner commutes,
joint traces reduce by diagonalization to that same pencil, so
[Hirche, Theorem IV.8 and Lemma IV.10](https://arxiv.org/pdf/2004.14408#page=7)
give the BSC inequality. The Lean proof does not assume these
external results. This observation alone does not classify equality,
compare the two candidate branches, or treat two noncommuting inputs.

### Proof map

Use the seven sixth-order words u,v,w,x,y,z,q in
[SixthWords](FormalResearch/Quantum/SixthWords.lean). Write

    m=(2u+2v+w)/5, n=(2x+2y+z)/5, p=32K=1+15m+15n+q,
    h(t)=1+15t+15t²+t³=p, 0≤t≤1.

[LowerSixCurve](FormalResearch/Quantum/LowerSixCurve.lean) and
[LowerSixEntropy](FormalResearch/Quantum/LowerSixEntropy.lean)
prove existence, uniqueness and the inverse identities for the
ordinary binary entropy b(r)=−log(r⁶+(1−r)⁶)/5 on [0,1/2].
The normalization gives tr A⁶=1. The [first step](FormalResearch/Quantum/LowerSixGram.lean)
uses symmetrized cubics rather than an assumed ordering of the seven
words. For C=8u−2v−6w and D=8x−2y−6z, both nonnegative,

    45(n−2tm+t²) = 5‖ABB+BAB+BBA−3t AAA‖² + 3t C + D,
    45(q−2tn+t²m) = 5‖t(AAB+ABA+BAA)−3 BBB‖² + 3t D + t² C.

The [price envelope](FormalResearch/Quantum/LowerSixEnvelope.lean)
then yields m ≤ t and q ≥ t³, including for noncommuting states.
Consequently 1+15m a+15n a²+q a³ ≤ h(ta) for 0≤a≤1. Its slack is
exactly a(1−a)[15(t−m)+a(q−t³)].

Suppose now the **first** input commutes. Its three two-B words
coincide, as do the three four-B words, and m≥n≥q. With primes for
the second input, the [exact tensor price](FormalResearch/Quantum/LowerSixProjected.lean)
is 1+15mm′+15nn′+qq′. Replacing (m′,n′,q′) by (s,s²,s³), h(s)=p′,
increases this price by

    15(m−n)(s−m′) + (n−q)(q′−s³) ≥ 0.

Applying the envelope at a=s now gives p₁₂ ≤ h(ts). A trace-level
swap and normalized commutation [give the price bound](FormalResearch/Quantum/LowerSixBounds.lean)
handle the reversed input order. For interior parameters, equality
forces [both moment triples](FormalResearch/Quantum/LowerSixTight.lean)
to be symmetric. The [commutator and vanishing cubic](FormalResearch/Quantum/LowerSixBalanced.lean)
recover both matrix identities on the original blocks. The zero
eigenspace is retained throughout. Endpoint sufficiency follows
by matching the erasure upper and direct lower bounds.

To compare the two candidate branches, let h(t)h(v)=32 and W(t)=t(1−t).
The [secant lemma](FormalResearch/Quantum/LowerSixSecant.lean) gives
(1+7t)(1+7v) ≤ 8 and controls F(t)=(t²+15t+15)(t²+16t+31) via
the slope (1+7t)/(4+7t). This proves the required monotonicity on
the implicit cubic curve without differentiating an inverse. Since

    31(h(ts)−1)−(h(t)−1)(h(s)−1) = 15W(t)W(s)(16+t+s+2ts),

[LowerSixBranches](FormalResearch/Quantum/LowerSixBranches.lean)
compares the BSC and PSC prices, including the seam.

**Recovery.** Same build, import/prohibited-token checks, axiom audit,
fresh replay and preceding controls. Cumulative local build: 3,039 jobs
and 983 named standard-only axiom checks. All imports, the prohibited-token
scan and fresh kernel replay passed. Run also
`OPENBLAS_NUM_THREADS=1 python3 -B scripts/check_lower_six_mixed.py`.
Direct spectral controls: 600 strict mixed pairs (480 low / 120 high,
minimum direct slack 2.68·10⁻⁶ nats), 491 predicted equalities (maximum
error 1.56·10⁻¹⁵). For two noncommuting pure inputs with complementary
parameters .15 and .19 the stronger direct inequality fails by about
.008896 nats, while the conjectured high branch agrees to 2.3·10⁻¹⁶.
This negative control is **not** a counterexample to (V.15).

**Remaining obstruction.** If neither pair commutes, the aggregate
product above loses two covariance terms among the two- and four-B
necklaces. The signs in the Gram tests control each input separately;
using those tests alone to discard the covariance is not justified.

## Order six: pure-state partners and sharpness on a union

This extends the previous mixed theorem in a genuinely different
direction. Either input may be a fair pure-state channel (two arbitrary
unit vectors, not necessarily distinct or orthogonal). Its partner may
have arbitrary finite dimension, spectrum, commutation and prior. In
particular, **neither original pair needs to commute**. The all-square
sharp expression in this class is the *complementary* PSC branch

    H + G − log 2 + b(b⁻¹(log 2−H) ∗ b⁻¹(log 2−G)).

Use [hgt_V5_six_pure](FormalResearch/Quantum/LowerSixReflected.lean)
for the paper-facing two implications. The underlying [dual bound and
matrix rigidity](FormalResearch/Quantum/LowerSixDualExact.lean)
need only that one normalized pair commutes after doubling (defined
below). An endpoint on either side suffices for equality. In the
interior, equality holds iff *both* doubled pairs commute and each
doubled bias squared equals its own squared-bias parameter times its
doubled total squared.

[LowerSixPureSharp](FormalResearch/Quantum/LowerSixPureSharp.lean)
proves that **every** pair of fair pure channels gives exactly this
formula. `hgt_V5_six_pure_minimum` constructs fair qubit witnesses at
each prescribed (H,G) in [0,log 2]² and compares them with all
dual-commuting-on-one-side competitors. Finally
`hgt_V5_six_union_minimum` takes the union of the direct and doubled
classes: a direct commuting pair on either side **or** a commuting
doubled pair on either side. The original two-branch conjectured
expression is the exact minimum throughout this union. Both qubit
constructions attain the seam. This is **not** unrestricted order six.

### Rectangular Gram argument

Let A,B be the normalized total and bias. Set X=A+B, Y=A−B and
U=√X, V=√Y. Use the doubled matrices

    C = diag(X,Y),      D = [  0  UV ]
                            [ VU   0 ].

For Ψₘ(A,B)=tr((A+B)ᵐ+(A−B)ᵐ)/2, the following identities are
formalized for **every positive integer m** in
[LowerSixRect](FormalResearch/Quantum/LowerSixRect.lean) and
[LowerSixBlock](FormalResearch/Quantum/LowerSixBlock.lean):

    Ψₘ(C,D) = 2ᵐ tr Aᵐ,
    Ψₘ(C⊗C′,D⊗D′) = 2ᵐ⁺¹ Ψₘ(A⊗A′,B⊗B′).

Indeed C+D is the outer Gram product of the column (U,V)ᵀ. Its
inner Gram product is 2A. For the tensor identity, use columns with
nonzero blocks (U⊗U′,V⊗V′) and (U⊗V′,V⊗U′) respectively on the even
and odd pairs of positions. Their ranges are orthogonal; their inner
Gram products are 2(A⊗A′ ± B⊗B′). Changing the sign of one V handles
the other sign. No inverse, full support or diagonalization of a tensor
product is required.

[Normalize](FormalResearch/Quantum/LowerSixDual.lean) C,D by
(2p)⁻¹ᐟ⁶ where p=Ψ₆(A,B)=32K. The three prices then transform as

    (p,q,r) ↦ (32/p, 32/q, 32r/(pq)).

Apply the already proved direct bound to the new matrices; it needs
only positivity, trace normalization and one commuting pair, not
that the coordinates be reconstructed as a particular CQ channel.
Applying the direct iff argument at the same time proves rigidity,
including the endpoints by the erasure inequality.

For a fair pair of rank-one projectors P,Q, write M=(P+Q)/2 and
T=P−Q. Since MT+TM=T and tr T=0, in an eigenbasis of M only the
1/2-eigenspace can contribute to the diagonal of T; its sum is
zero. Thus tr f(M)²P = tr f(M)²Q for **every** real spectral weight
([LowerSixPure](FormalResearch/Quantum/LowerSixPure.lean)). In
particular X,Y are equal-trace rank-at-most-one matrices. They satisfy
X²=cX and Y²=cY with the same c, which gives [CD=DC](FormalResearch/Quantum/LowerSixReflects.lean).
Rank-one compression further forces [the precise squared-bias
identity](FormalResearch/Quantum/LowerSixPureShape.lean).

To achieve any H, put t=b⁻¹(log 2−H), a=(1−t)/(t⁶+(1−t)⁶)¹ᐟ⁶,
b₀=t/(t⁶+(1−t)⁶)¹ᐟ⁶ and use vectors (a³,±b₀³).
Their [price](FormalResearch/Quantum/LowerSixPurePrice.lean) is
(tr A)⁶=(a+b₀)⁶, including both endpoints. See
[LowerSixPSC](FormalResearch/Quantum/LowerSixPSC.lean).

**Recovery.** Same build, audit, import, prohibited-token checks,
fresh replay and preceding controls. Cumulative local build: 3,052
jobs and 1,062 named standard-only axiom checks. Run also
`OPENBLAS_NUM_THREADS=1 python3 -B scripts/check_lower_six_pure.py`.
There are 600 pure-vs-quantum comparisons (480 low / 120 high, 591
with PSC slack above 10⁻⁹ nats), 741 predicted equalities (maximum
error 3.36·10⁻¹⁴), and 100 block identity controls at nine integer
orders. The all-square PSC inequality fails by .008896 nats on the
two BSCs with crossovers .15 and .19, where the direct bound is
tight. A separate numerical negative control reproduces a spurious
.01109-nat gap from treating a positive eigenvalue below 2·10⁻¹²
as zero. For exactly diagonal marginals the check preserves every
positive eigenvalue, including witness products below 10⁻¹⁹.

The outstanding case is when both original pairs and both doubled
pairs fail to commute. The block identities exchange the two branches
but do not by themselves bound the remaining necklace covariances.

## Reciprocal-order Petz output of a CNOT

Private stack on #11, base
`ca88de4796721d7f019bfa985308f739ba935dfc`. Primary source:
[Hirche, Guan and Tomamichel, arXiv:2305.02589v1](https://arxiv.org/pdf/2305.02589v1),
(IV.1–2), (V.3), (V.6–8) and (V.15–17). The paper names the
conditional entropy in (V.17) and points to the chain rule. It does
not print the scalar bounds below as an additional numbered
conjecture. They are consequences of the earlier down-arrow bounds,
**not** an independent priority claim.

### Literal finite-dimensional statement

Use m>1 integral and α=1/m. Inputs are independent binary CQ states
P,Q and R,S: finite complex PSD blocks with tr(P+Q)=tr(R+S)=1.
For the fair convention of (V.3), multiply each trace-one branch
by 1/2. Neither invertibility nor commutation is assumed. The
[Petz up-arrow definition](FormalResearch/Quantum/PetzCNOT.lean)
starts at the actual joint density matrix T:

    upₘ(T) = log tr[(Tr_bit T^(1/m))^m] / (m−1).

`up_formula` proves the factor α/(1−α). With register order
(X₂, X₁+X₂, B₁B₂), the [CNOT](FormalResearch/Quantum/PetzCNOT.lean)
direct sum has blocks P⊗R, Q⊗R, Q⊗S, P⊗S. The first pair belongs to
X₂=0; the second pair to X₂=1. It is the same state as (V.6) with
the classical registers displayed in the opposite order. The
construction proves positivity, trace one, and that tracing out X₂
really gives the preceding parity state. For the Petz calculation
one must take the fractional power **before** tracing out X₂.
`cq_action` and `cq_root` establish that step by paired eigenbases.

Let H,G be the two Petz input entropies, J=upₘ(CNOT), L=log 2,
a=exp((1−m)H), b=exp((1−m)G), δ=2^(1−m), and ∗ the binary
convolution. For **m=4,5,6,7**, [hgt_V_17_bec](FormalResearch/Quantum/PetzLower.lean)
and `hgt_V_17_bec_fair` prove

    J ≥ H+G − log((δ−a)(δ−b)/(1−δ)+δ)/(1−m).

The final +δ is inside the log, as in the erasure normalization
documented above. `Match.bec` proves equality iff one of the two
*inverse transformed* input pairs is an erasure experiment.

For **m=4,5**, [hgt_V_17_four and hgt_V_17_five](FormalResearch/Quantum/PetzUpper.lean)
also prove, writing f(r)=log(r^m+(1−r)^m)/(1−m) and taking the
proved inverse on [0,1/2],

    H+G ≤ L  →  J ≤ H+G−f(f⁻¹(H)∗f⁻¹(G)),
    H+G ≥ L  →  J ≤ L−f(f⁻¹(L−H)∗f⁻¹(L−G)).

The scalar f in these formulas has order **m**, not 1/m. Both
inequalities apply at the seam. This calculation uses no
purification duality theorem or unproved entropy comparison.

### Why channel priors matter

[The forward construction](FormalResearch/Quantum/PetzForward.lean)
and `hgt_V_8` implement the full power in (V.8), divided by the
**single joint trace**. In [fair_prior_control](FormalResearch/Quantum/PetzPrior.lean),
the fair subnormalized matrices diag(1/2,0), diag(1/4,1/4) transform
at order four to traces **4/11, 7/11**. This is not a counterexample
to an entropy inequality. It means a theorem stated only for fair
inputs could not simply be reused on the transformed pair without
an extra argument. The earlier order-specific bounds and this proof
both allow arbitrary priors.

For the converse, begin at given Petz blocks P,Q. Define

    c = tr(P^(1/m)+Q^(1/m))^m,     λ = c^(−1/m),
    U = λ P^(1/m),  V = λ Q^(1/m),  A=U+V,  D=A^((m−1)/2).

Take the [inverse channel](FormalResearch/Quantum/PetzLift.lean)
(DUD, DVD). Its sum is A^m, trace one; its two sandwiched blocks
are exactly U,V. The inverse power cancels on the support of A,
which contains both summands. This yields
[the two inverse identities](FormalResearch/Quantum/PetzInverse.lean)
`tilted_surjective` and `lifted_surjective` for every positive integer m.
The proof of [the trace identities](FormalResearch/Quantum/PetzChain.lean)
gives K_down=λ^m=1/c and
K_down,XOR=(λλ′)^m K_up,CNOT. Taking logs gives both
`hgt_V_7` and `inverse_chain` for every integer m>1. Notation:
the subscript in the two Lean names `hgt_V_7` and `hgt_V_8` denotes
an **equation number**, not a conjecture number.

No new package or dependency change. This stack reuses the CQ,
support, tensor and down-arrow infrastructure above. The review of
Physlib and [Lean-Quantum](https://github.com/Hayata-Yamasaki-Group/lean-quantum)
did not identify a drop-in proof of this conditional Petz CNOT formula
and inverse for subnormalized branches on the pinned revision.

### Verification and recovery

From the repository root:

    lake build
    lake env lean FormalResearch/Audit.lean
    python3 scripts/check_imports.py
    lake env leanchecker --fresh FormalResearch
    OPENBLAS_NUM_THREADS=1 python3 -B scripts/check_petz.py

Local build: 3,064 jobs and 1,131 named checks. The allowlist is
`propext`, `Classical.choice`, `Quot.sound`. All named checks,
fresh replay, the proof-token scan and import checks passed.
The NumPy script evaluates the literal CNOT state directly. For
each denominator 4,5,6,7: 90 full-rank and 60 controlled-overlap
pure pairs, plus 63 erasure cases. The maximum chain and channel
round-trip error was 5.10·10⁻¹⁴; maximum erasure error 6.67·10⁻¹⁶.
Each upper bound was tested in both regions (60 low, 90 high).
A rational check recovers the first prior 4/11, 16/57, 16/77,
64/429 respectively. These numerical tests are not Lean dependencies.
The random pure-pair exploratory test reached 1.48·10⁻⁸ chain or
round-trip error in double precision; keep the controlled-overlap
test distinct from the numerical conditioning of arbitrary kernels.
No claim for unrestricted upper bounds beyond m=4,5 or arbitrary
real orders.

## Sharp Petz output bounds, original matrix tests and register sizes

The equality and attainment questions at the first checkpoint are
now resolved for the orders claimed there.

* Every m=4,5,6,7: [hgt_V_17_bec_iff](FormalResearch/Quantum/PetzErasure.lean)
  says the lower bound is tight **iff an original pair** is a genuine
  erasure experiment. [Powers and roots](FormalResearch/Quantum/PetzOrthogonal.lean)
  preserve the three orthogonal sectors. The existing cubic criterion
  gives the analogous equivalence for support normalization.
* [hgt_V_17_small_minimum](FormalResearch/Quantum/PetzSmall.lean) attains
  that minimum for **every** H,G in [0,log 2], with **one fair qutrit
  and one fair qubit**. Competitors may have arbitrary finite dimensions
  and arbitrary priors. For fair inputs and interior H,G the register
  sizes are optimal: at least two dimensions each, and at least three
  on one side. Thus the joint side-information dimension is at least
  six. This necessity is a statement about *fair* inputs at the lower
  endpoint, not all inputs at intermediate J.
* At m=4 and 5, [hgt_V_17_four_maximum and hgt_V_17_five_maximum](FormalResearch/Quantum/PetzMaximum.lean)
  give the exact upper endpoint for every H,G using **two fair qubits**.
  The two inequalities from the first checkpoint are simultaneous
  equalities on the seam. [Swaps](FormalResearch/Quantum/PetzSwap.lean)
  proves why these particular powered channels stay fair: the original
  symmetric pair has a swapping involution, even when it is singular.
  This is more than numerical attainment or an infimum statement.

For an erasure pair P=A+C, Q=B+C with orthogonal A,B,C, the [exact
Petz cost](FormalResearch/Quantum/PetzErasureCost.lean) is
1+(2ᵐ−2) tr C. Choose tr C=(exp((m−1)H)−1)/(2ᵐ−2) for the desired
H and give both revealing sectors trace 1/2−tr C. The [qutrit](FormalResearch/Quantum/PetzMinimum.lean)
puts each sector on a coordinate axis. For the other input
[a qubit](FormalResearch/Quantum/PetzSym.lean) suffices for arbitrary
G. In the interior all three sectors on the erasure side are nonzero.
A [rank argument](FormalResearch/Quantum/PetzDimension.lean) chooses
a column from each support and constructs an explicit left inverse.
[The obstruction](FormalResearch/Quantum/PetzObstruction.lean)
also rules out a one-dimensional partner: fairness would force
identical branches and hence maximal entropy.

The [upper iff](FormalResearch/Quantum/PetzRigidity.lean) is in
original-root coordinates only. For each pair let
c=tr(P^(1/m)+Q^(1/m))ᵐ, X=c^(−1/m) P^(1/m), Y=c^(−1/m) Q^(1/m).
Write D=2^(m−1). Define p₄(z)=√(8+z)−3, p₅(z)=√((4+z)/5)−1.
A test of (M,T) at parameter v means MT=TM and T²=vM².

* An endpoint 0 or log 2 on either side suffices.
* Otherwise, below the seam both inputs must pass the test for
  (X+Y,X−Y) at pₘ(D/c).
* Above the seam, both must pass the doubled test: M=diag(2X,2Y),
  T has zero diagonal blocks and off-diagonal blocks √(2X)√(2Y)
  and its adjoint, v=pₘ(c).
* On the seam either joint test suffices; do not mix the two tests
  independently across the inputs.

See [PetzTests](FormalResearch/Quantum/PetzTests.lean) for the
algebraic reduction. The order and normalization parameters are
computed from the actual two input states.

**Recovery.** Same checks, plus
`OPENBLAS_NUM_THREADS=1 python3 -B scripts/check_petz_sharp.py`.
At each of the four orders: 169 qutrit/qubit minima (maximum absolute
error 3.34·10⁻¹⁶ nats) and 182 further erasure equalities (1.12·10⁻¹⁵).
Each upper iff matched 588 predicted equalities and 1,093 strict
pairs, including endpoints, the seam and mixed examples. Maximum
equality error 1.45·10⁻¹⁵; minimum strict slack 9.67·10⁻⁵. A negative
control at m=5: dropping a 1.40·10⁻¹⁴ positive eigenvalue by a hard
rank threshold creates a false .002793-nat gap. The diagonal check
therefore retains every positive entry. The script is separate from
the Lean proofs.

Cumulative local build: 3,077 jobs and 1,196 named standard-only
checks. Imports, proof-token scan and fresh replay passed. That
checkpoint identified only extrema; the next one fills the interval.

## Complete attainable entropy regions, not just extrema

**New question beyond the two conjectured bounds.** If the two input
entropies and one combined entropy are prescribed, must there be
large quantum registers to realize them? In the following cases **one
fair qutrit and one fair qubit suffice**, even if the original pair had
arbitrary priors and dimensions. This concerns three real entropies,
not equivalence of channels or simultaneous compression for different
orders. The small witnesses even have involutions swapping their
branches. The order and normalization are exactly as in the CNOT
section, sourced to [HGT v1](https://arxiv.org/pdf/2305.02589v1#page=7).
The region and size statements are our extensions, not quotations
of a claimed theorem in that paper.

Write L=log 2. H,G denote the two input entropies in the relevant
picture. Z is the **sandwiched down-arrow** entropy of the parity at
order m. J is the **Petz up-arrow** conditional entropy of the second
bit given parity and both registers at order 1/m. The proved state
correspondence exchanges them by J=H+G−Z. Use

* z(r)=rᵐ+(1−r)ᵐ, h(r)=log(z(r))/(1−m), i=h⁻¹ on [0,1/2],
  r∗s=r(1−s)+(1−r)s;
* D=h(i(H)∗i(G)), P=H+G−L+h(i(L−H)∗i(L−G));
* δ=2/2ᵐ, a=exp((1−m)H), b=exp((1−m)G),
  E=log((δ−a)(δ−b)/(1−δ)+δ)/(1−m).

**m=4,5, no restriction on the finite input states.** The exact
region is H,G in [0,L], Z ≤ E, plus Z ≥ D if H+G ≤ L and Z ≥ P if
H+G ≥ L. Both constraints are included on the seam. For Petz replace
Z by H+G−J throughout. See
[petz_four_region, petz_five_region](FormalResearch/Quantum/PetzRegion.lean)
and [sandwiched_four_region, sandwiched_five_region](FormalResearch/Quantum/PetzDownRegion.lean).
The corresponding `*_small` and `*_compression` theorems identify
the exact same set with the fixed side dimensions 3 and 2. All
quantifiers are over actual matrices. The erasure endpoint at
interior H,G needs at least 3 on one side and at least 2 on both
among fair realizations; see [down_product_bound](FormalResearch/Quantum/PetzDownSize.lean)
for the independent down-arrow argument. A smaller universal product
therefore fails. This lower bound does **not** apply at every J or Z.

**m=6, three restricted regions.** In each case impose the property
on *either* input, not both; the other is fully quantum. Small
witnesses may always put the property on the qubit side.

1. `Model.classical`: one pair commutes. The exact lower endpoint
   for Z is D over the **entire** square.
2. `Model.aligned`: in the Petz picture one original pair P₀,P₁
   satisfies P₀²P₁=P₀P₁². In the sandwiched picture the corresponding
   condition is `Six.Reflects`, i.e. commutation in doubled normalized
   coordinates. This is not a cubic on the raw down-arrow states.
   The exact lower endpoint for Z is P over the **entire** square.
3. `Model.either`: the union has exactly the two-branch region
   stated above for m=4,5. It is not asserted to exhaust all states.

In all three the upper endpoint for Z is E, or equivalently the lower
endpoint for J is H+G−E. See [petz_six_region](FormalResearch/Quantum/PetzSixRange.lean)
and [sandwiched_six_region, sandwiched_six_union](FormalResearch/Quantum/PetzSixDown.lean).
The cubic test is exact: multiplying on each side by square roots
recovers the original intertwining relation; conversely a common
power or positive root preserves it, including on singular supports.
See [Aligned](FormalResearch/Quantum/PetzAlign.lean),
[doubled_iff_aligned](FormalResearch/Quantum/PetzDoubled.lean) and
[Match.reflects](FormalResearch/Quantum/PetzMatchClass.lean).
For example, take direct sums of two nonorthogonal pairs of rank-one
projections with common weights .13 and .37 on the two sectors.
This is generally neither a commuting nor a pure-state input, yet
the cubic holds. Swapping the two weights on just one side of the
pair can break it.

**Every integer m > 1, constructive direction only.**
[petz_inner_region and sandwiched_inner_region](FormalResearch/Quantum/PetzAllWitness.lean)
prove that every triple satisfying the displayed scalar constraints
has a fair 3×2 realization. The branch inverse is justified in Lean.
The converse is not being inferred beyond the proved orders/classes.
For an erasure first input with common block C the joint Petz cost
at *any* such denominator is

    exp((m−1)J) = 1 + 2 tr(C) (exp((m−1)G) − 1).

This follows by splitting the actual tensor powers into the three
orthogonal sectors, not by assuming an all-order extremality theorem.
See [erased_joint](FormalResearch/Quantum/PetzAllErasure.lean)
and [erasure_endpoint](FormalResearch/Quantum/PetzWholeFloor.lean).

### Why the size stays 3×2

The two fair qubit models before interpolation are explicit.
The diagonal branches are proportional to diag((1−r)ᵐ,rᵐ) and its
reverse. The phase branches are half the projectors onto
(√(1−r),±√r). Their input entropies are h(r), respectively L−h(r);
the output formulas in [PetzScalar](FormalResearch/Quantum/PetzScalar.lean)
follow from diagonal products or a two-vector Gram calculation.
Fix the second qubit once. Vary only the first from perfect knowledge
to the prescribed crossover, using 0→i(H) on the first arc and
1/2→i(L−H) on the second.

For intermediate input cost c, target cost A=exp((m−1)H) and full
cost F=2ᵐ/2, use weight w=(F−A)/(F−c) on that qubit and the remaining
mass on **one** common coordinate. Both the input and CNOT costs
are affine in w, proved by [actual unequal direct sums](FormalResearch/Quantum/PetzDirect.lean)
and [tensor reindexing](FormalResearch/Quantum/PetzSplit.lean). The
first cost stays A. The starting pair is an erasure and the final
cost is the model endpoint. [Path.fill](FormalResearch/Quantum/PetzPath.lean)
uses continuity, not an unproved monotonicity of the joint output;
the full-entropy endpoint bypasses any zero denominator. Finally
[small_duality](FormalResearch/Quantum/PetzDown.lean) transports
these witnesses without losing fairness, which uses the extra
[swapping symmetry](FormalResearch/Quantum/PetzLiftSwap.lean).

### Independent controls and recovery

Same build, named audit, import, proof-token and fresh-replay checks
as above. Cumulative local total: 3,111 jobs and 1,345 named
checks, only propext, Classical.choice and Quot.sound. Also run
`OPENBLAS_NUM_THREADS=1 python3 -B scripts/check_petz_region.py --high-precision`
(NumPy, plus mpmath for the final controls). The script numerically
inverts a sign-changing bracket, then constructs both matrix pictures
and checks all six entropies directly. It does not enter the proofs.

* 2,000 interpolated targets on both arcs at m=2,3,4,5,6,7,9,12,
  including endpoints. Maximum entropy/fairness residual 4.20·10⁻¹⁵.
* 200 targets from arbitrary complex matrix inputs per order m=4,5,
  half taken in each picture. Maximum residual 6.67·10⁻¹⁶.
* 100 one-side restricted m=6 cases. In particular 50 noncommuting
  distinct-scale cubic pairs passed both tests, and 50 swapped-weight
  negative controls failed as intended.
* Near-parallel rays are a numerical hazard. One generated marginal
  mode was positive at 1.12·10⁻¹², below the exploratory cutoff;
  a second whitened PSD branch had a computed minimum −1.65·10⁻¹¹.
  The corresponding two-dimensional sectors were re-evaluated at
  75 digits: the aligned residual was below 1.6·10⁻⁶⁹ while the
  swapped-weight controls stayed above .094.

No novelty or unrestricted order-six lower-bound claim. The first
unresolved unrestricted integer case of the two-branch inequality
in this stack remains m=6. For m=7 the erasure upper and its equality
test are already proved; the two-branch necessity is not.

## Sixth-order Walsh profile: unrestricted reduction, not a proof of V.5

**Scope.** The V.5 results for orders four, five and the two restricted
sixth-order classes above are unchanged. This layer targets arbitrary
finite quantum inputs at order six. It removes dimension and one
entropy branch from a *sufficient* test. Neither scalar test below is
assumed or asserted as an established inequality.

**Exact profile.** Set A and B to the normalized total and contrast
from `Side`. Write `l = portrait A B = (h,u,v,w,x,y,z,q)` for the
real cyclic traces of

    AAAAAA  AAAABB  AAABAB  AABAAB  AABBBB  ABABBB  ABBABB  BBBBBB.

Here h=1, and W=diag(1,6,6,3,6,6,3,1). The price p=32K₆ is the
weighted sum of the eight entries. The XOR price of independent inputs
with profiles l and r is **lᵀ W r**, even when neither pair commutes.
The [weighted Walsh matrix](FormalResearch/Quantum/SixSpectrum.lean)
D is the linear map `Spectrum.walsh`; D²=32 I and DᵀW D=32 W.
[The block computation](FormalResearch/Quantum/SixWalsh.lean) gives

    portrait (diagDual A B) (biasDual A B) = 2 D l,
    portrait (dualA A B p) (dualB A B p) = D l / p.

To compute a row of D, start with a plus sign and flip it after each
B of the indexing word. The two diagonal blocks in its doubled
product have traces equal to the traces of the products of A±B with
this sign sequence and its negative. A final square root is moved to
the front by cyclicity; no inverse is used at a zero eigenvalue.
Pair the two expansions and collect even words up to cyclic rotation.

**Two relaxations.** In [SixCuts](FormalResearch/Quantum/SixCuts.lean)
the linear tests x≥z, x−2y+z≥0, v+w≥y+z and the PSD tests

    [h  2u    v]         [q  2x    y]
    [2u 2(x+z) 2y]   and [2x 2(u+w) 2v]
    [v  2y    z]         [y  2v    w]

hold both on l and on D l/p. They are necessary, not claimed
sufficient for quantum representability. The PSD tests are squared
Frobenius norms of a·AAA+b·(ABB+BBA)+c·BAB and the exchanged cubic
for all real a,b,c. Their joint predicate with h=1 and price p is
`Spectrum.Window`.

Put f(t)=1+15t+15t²+t³. Given t,v in [0,1] with f(t)f(v)=32, the
weaker `Spectrum.Poly` at p=f(t) keeps just six inequalities on l
and six on D l/p. Besides the three linear tests above they are
u−4v_word+3w≥0, the first quadratic form at (−3t,1,1) and the
second at (−1,t,−t). On the reflected vector replace t with v.
Thus for fixed parameters only two linear equations and twelve
linear inequalities per profile remain.

[SixReduction](FormalResearch/Quantum/SixReduction.lean) proves:
if lᵀ W r ≤ f(ts) for all parameters 0≤t,s≤1 with f(t)f(s)≥32
and profiles in the above windows (or even just their polytopes),
then **both** branches of HGT (V.15) hold at six for arbitrary priors
and all dimensions. The reflected triple (32/p,32/q,32r_price/(pq))
accounts for the other branch. Equivalently a failure of the original
two-branch bound would force a finite polynomial obstruction
(`hgt_V5_six_countercertificate`). The reverse implication is **not**
proved: a bad point of the relaxation may have no quantum realization.
This is separate from results with a commuting input, regardless of
the range of orders covered by those results.

**Numerical controls, not proofs.** Run the same full build, audit,
kernel replay and imports as above plus:

    OPENBLAS_NUM_THREADS=1 python3 -B scripts/check_six_walsh.py --vertices

The script derives D independently by signed subset expansion, checks
480 raw block profiles and 240 independent complex XOR prices, and
enumerates floating-point intersections for 190 parameter pairs
(444,003 vertex pairs here, maximum absolute deviation of the maximum
from the BSC price < 2·10⁻¹⁴). NumPy suffices without `--vertices`;
the finite sweep uses SciPy. It is not a continuous-parameter
certificate. Removing the reflected constraints is genuinely weaker:
at t=s=1/4 the rational profile
(448,164,54,32,54,32,54,25)/448 passes the six direct cuts but exceeds
f(ts) by 3747/50176. Its raw reflected x−2y+z is −1/16, so it
cannot be a quantum counterexample.

**Recovery.** Cumulative 3,119 local build jobs, 1,383 named axiom
checks under the three standard axioms only, imports, prohibited-token
scan and fresh replay. Next target: a polynomial certificate uniform
in the parameters. First try the square t,s≥1/2 by centering each
profile at (1,t,t,t,t²,t²,t²,t³), controlling a single quadratic form
by products of Gram and commutator margins, then polarizing.

## Unrestricted order-six result on two entire entropy squares

**This is an unconditional theorem on a restricted set of entropies,
not a conditional claim about the preceding relaxation.** Let

    L = ln 2,    C = ln(256/99)/5 = 0.1900115… nats = 0.2741286… bits.

If H,G are **both** in [0,C] or **both** in [L−C,L], HGT (V.15)
holds at order six without any restriction on the input class.
In particular both input pairs may be noncommuting, mixed, outside
the doubled-commuting class, of arbitrary finite dimension and with
arbitrary priors. See [SixSquareHGT](FormalResearch/Quantum/SixSquareHGT.lean):

* `hgt_V5_six_squares` is the fair-input specialization starting from
  four complex PSD trace-one branches. `squares_bound` needs only
  that the two subnormalized pairs each have total trace one.
* `hgt_V5_six_squares_minimum` proves attainment by fair qubit
  inputs at every prescribed pair in the two squares, against all
  finite competitors. `low_square_sharp` and `high_square_sharp`
  give iff tests. Apart from an endpoint input (entropy 0 on the
  lower square, L on the upper), both inputs must have
  `ClassicalShape` or both `DualShape`, respectively.
* [PetzSixSquares](FormalResearch/Quantum/PetzSixSquares.lean)
  transfers through the exact chain rule. Both the sixth-order
  sandwiched XOR region and the reciprocal one-sixth Petz CNOT region
  are exactly their scalar bands on these squares. Every attainable
  triple has a fair 3-by-2 realization. This concerns three numbers,
  not a compression of the channels. No printed conjecture is
  attributed to (V.17) itself.

**Proof.** Write p=f(t) and W=t(1−t). The cutoff is t≥1/2,
or p≥99/8; reflection replaces p with 32/p. Center each profile
at b(t)=(1,t,t,t,t²,t²,t²,t³). With the same word names as above set

    a = t−(2u+2v+w)/5,    b = q−t³,
    c = u−w, d = u−4v+3w, e = x−z, g = x−4y+3z.

These six numbers are nonnegative by the smooth envelope and
commutator squares. Write X for this vector (the last entry is
named f in Lean). The inner product inherited from the word
multiplicities has quadratic form

    Q(X) = 30a²−2ab+(16/15)b²
           +(21/8)(c²+e²)+(3/4)(cd+eg)+(9/40)(d²+g²).

[Seven supports](FormalResearch/Quantum/SixBallQuantum.lean)
give the [polynomial certificate](FormalResearch/Quantum/SixBall.lean)

    Q(X)+(a²+b²)/125 ≤ W(30a+b).

The supports are three homogeneous cubic tests at the BSC point,
two signed commutator tests, and two reflected tests. Each is
multiplied by a linear form with nonnegative integer coefficients.
After subtracting these products from 100000 times the proposed
slack, all 27 nonconstant coefficients are positive (minimum 160).
The multipliers were found by linear programming; Lean checks the
actual seven products and polynomial arithmetic. No numerical
oracle is used in the proof.

For profiles with parameters t,s and offsets X,Y the exact deficit is

    f(ts)−p_XOR = W(s)(15a_X+s b_X)+W(t)(15a_Y+t b_Y)−⟨X,Y⟩.

[Polarization](FormalResearch/Quantum/SixPolarBound.lean) bounds
2 W(t)W(s) times this deficit from below by

    [W(s)²(a_X²+b_X²)+W(t)²(a_Y²+b_Y²)]/125.

At zero width the corresponding offset vanishes. Otherwise equality
forces both smooth envelopes to saturate, recovering the matrix
equations. Reflecting both inputs proves the other square.

**Recovery.** Same build, named audit, imports, prohibited-token scan
and fresh replay; 3,131 jobs, 1,434 named checks using only the three
standard axioms. Run
`OPENBLAS_NUM_THREADS=1 python3 -B scripts/check_six_squares.py`.
This recomputes 27 exact rational coefficients, then independently
checks 200 fair full-rank genuinely noncommuting input pairs outside
both previous classes in each square and 96 boundary/interior
targets. Small witness reconstruction errors were below 10⁻¹⁵.
The earlier one-sided obstruction is also checked in
[SixNegative](FormalResearch/Quantum/SixNegative.lean).

Next target: strengthen the radius estimate towards t=1/4 using
reflected cubic supports on short parameter intervals. Unequal
sides of the entropy midpoint generally need a different argument.

## Same-half theorem at six, including the shared corner

**Unconditional on half of the full entropy square.** For arbitrary
finite-dimensional, independent binary CQ inputs, suppose H and G
are both ≤ (ln 2)/2 or both ≥ (ln 2)/2. No assumption of commutation,
rank, purity or a specific prior. In the notation of Hirche–Guan–
Tomamichel [arXiv:2305.02589v1](https://arxiv.org/abs/2305.02589v1)
p. 7, Conjecture V.5, (V.15), both branches hold at order **6**.
This supersedes the domain restriction in the previous checkpoint.
Opposite open halves are **not** covered in general.

* [SixHalfHGT](FormalResearch/Quantum/SixHalfHGT.lean)
  `hgt_V5_six_same_half` specializes to the literal normalized
  fair-bit hypotheses. `same_half_bound` permits subnormalized
  branches with total trace one. `hgt_V5_six_same_half_minimum`
  gives a true minimum at every prescribed pair in this domain,
  with witnesses on two fair qubits even against arbitrary priors.
* [SixHalfEntropy](FormalResearch/Quantum/SixHalfEntropy.lean)
  `low_half_sharp` and `high_half_sharp` prove iff equality. A
  zero-entropy input on the lower half or an entropy-ln 2 input
  on the upper gives equality. Otherwise the two low-side shapes
  must both be classical (commutation and proportional squares),
  the two high-side shapes both reflected. At H=G=(ln 2)/2,
  exactly the **union** of these two pairwise conditions works.
  In particular one cannot simply mix the minimizing types.
* [PetzSixHalf](FormalResearch/Quantum/PetzSixHalf.lean) transfers
  through the exact finite-dimensional chain rule:
  `hgt_V_17_same_half`, `petz_same_half_region`,
  `sandwiched_same_half_region` and the corresponding
  `*_same_half_compression` give both scalar bands and fair 3-by-2
  realizations of all attainable triples, for the reciprocal
  one-sixth Petz CNOT and order-six sandwiched XOR respectively.
  The CNOT conclusion is derived, not attributed as a printed
  inequality in (V.17). Three entropies, not channels, are matched.

**Why the midpoint works.** Use the centered profile (a,b,c,d,e,f)
of the preceding checkpoint and write F(t)=1+15t+15t²+t³,
z=F⁻¹(√32) on [0,1], W=t(1−t),
G₅=120W−240a+8b−45c−3d+45e+3f. The new one-input estimate
[Sector.center](FormalResearch/Quantum/SixHalfBall.lean) is

    Q(X) + d G₅/10⁶ ≤ W (30a+2z b)       for every z ≤ t ≤ 1.

A strictly positive definite loss in a,b would be false at the
corner: the reflected extremizer is different from the classical
one. The product loss is adapted to this degeneracy. On [z,3/10]
the proof centers four reflected linear supports at z, checking
their remainders by a rational enclosure
24795762/10⁸ ≤ z ≤ 24795763/10⁸. A 26-product quadratic
[identity](FormalResearch/Quantum/SixCenterIdentity.lean)
recovers the exact slack times a positive polynomial **modulo
F(z)²−32**. The equality uses the algebraic root, never its
decimal approximation. [Each multiplier](FormalResearch/Quantum/SixCenterPositive.lean)
is signed separately. On [3/10,11/20] and [11/20,1] the
[Belt](FormalResearch/Quantum/SixBelt.lean) and
[Far](FormalResearch/Quantum/SixFar.lean) proofs use rational
supports with positive Bernstein remainders. Search and lattice
basis reduction only found the certificates; they do not justify
any theorem.

Polarization adds 2W(t)(s−z)b_X to the first loss and the
swapped term to the second. Away from the common corner one vanishing
b forces balanced matrices by the odd Gram test. At the corner d=0
forces the double commutator to vanish; G₅=0 forces commutation
of the squared reflected total with reflected bias, hence commutation
after taking the positive square root. See
[SixHalfComm](FormalResearch/Quantum/SixHalfComm.lean),
[SixHalfCenter](FormalResearch/Quantum/SixHalfCenter.lean)
and the two orientations in
[SixHalfDual](FormalResearch/Quantum/SixHalfDual.lean).

**Recovery.** `lake build` (3,151 jobs),
`lake env lean FormalResearch/Audit.lean` (1,531 named checks,
only propext, Classical.choice, Quot.sound), imports, prohibited-token
scan and `lake env leanchecker --fresh FormalResearch`. Also run:

    OPENBLAS_NUM_THREADS=1 python3 -B scripts/check_six_half.py

With NumPy and SymPy this independently rebuilds the central
certificate from cyclic words, reading only the 27 multiplier/scale
polynomials. It also checks 200 fair full-rank noncommuting examples
in the newly covered halves, outside both previous input classes,
and explicit center witnesses. Largest recovery error <10⁻¹⁵.
Classical/classical and pure/pure agree with the midpoint bound to
roundoff; classical/pure is larger by ~0.01418 nats. Extending just
the classical formula past 1/2 bit fails on the pure witnesses.

Next target: noncentral pairs straddling (ln 2)/2. The harder
equality set is the whole seam F(t)F(s)=32. For those pairs both
classical/classical and reflected/reflected saturate. A natural
alternative to polarization is to pair direct supports on one
input with reflected supports on the other.

## Full order-six triangle: Lean reduction + exact rational candidate

**Status distinction.** The same-half, one-sided and endpoint results
above are still unconditional Lean theorems. The remaining cases of
Hirche–Guan–Tomamichel [arXiv:2305.02589v1](https://arxiv.org/abs/2305.02589v1)
p. 7, Conjecture V.5, (V.15), both branches at order 6, reduce in Lean
to **one scalar certificate family**. Below is a proposed proof of that
family with a standalone, exact rational-arithmetic checker. Its last
step has not been verified by the Lean kernel. No floating-point LP,
finite grid, entropy test or external checker is used as a Lean premise.

### What Lean checks here

[SixTriangle](FormalResearch/Quantum/SixTriangle.lean)
`hgt_V5_six_of_triangle` proves the literal two inequalities for
finite PSD pairs of total trace one, given `Triangle`. As before,
this includes the equiprobable case and does not assume commutation
of either input. It suffices to bound the joint price by h(ts) for
input prices h(t), h(s) with product at least 32. The complementary
branch then follows by reflection. Order the two inputs so t ≥ s,
put h(t)h(v)=h(k)h(s)=32, and write z₀ for the midpoint,
h(z₀)²=32. The only domain left is

    z₀ < k ≤ t < 1 ,     0 ≤ s,v ≤ 1 .

This includes the noncentral seam t=k. The endpoint t=1 is handled
separately. Here h(x)=1+15x+15x²+x³; t,k,s,v are **squared biases**.

Use column offsets X,Y from SixOffset. Denote the matrix of `score`
by Q and that of `spin` by R, with R²=32I. Write a(t)=(15,t,0,0,0,0)ᵀ,
e=(0,0,1,0,0,0)ᵀ. With d=1−t,

    r_t = h(t) v(1−v)/(td),
    C_t = (A_t,B_t,8,8t,0,8d)ᵀ,
    A_t = (r_t(16+v)−26t/5−46)/31,
    B_t = (r_t(30v+15)+30t−78)/31,
    X̄ = R X + td C_t .

The definition of r_t in [SixSpin](FormalResearch/Quantum/SixSpin.lean)
has no endpoint singularity. X̄ is the reflected offset scaled by
the original price. Analogously Ȳ corresponds to s and its dual k.
Let H(t) consist of ten rows: the six coordinate rows, `sGap`/2,
then `bend₀`, `bend₁`, `bend₂` divided by 100. L(t) is its first
nine rows. [SixTangent](FormalResearch/Quantum/SixTangent.lean)
establishes H(t)X, H(v)X̄, H(s)Y, H(k)Ȳ ≥ 0 componentwise.

[SixWedge](FormalResearch/Quantum/SixWedge.lean) gives

    λ = (a(t)ᵀC_k − a(k)ᵀC_t)/(2 r_t)
      = 15/62 ((r_k/r_t) κ(t,s) − κ(k,v)) ≥ 0,
    κ(t,s) = 16+t+s+2ts.

For any bilinear form F, [SixPin](FormalResearch/Quantum/SixPin.lean)
constructs V=`pin F` with C_tᵀV=a(t)ᵀ and
VC_k=a(k)−λRᵀe/4. [SixCross](FormalResearch/Quantum/SixCross.lean)
then gives the exact identity, writing p₁₂ for the joint price,

    U = −(Q + λeeᵀ + RᵀV) R / 32,
    h(ts)−p₁₂ = Xᵀ U Ȳ + X̄ᵀ V Y + λ X_c Y_c .

Thus U nonnegative on the product of the t,k tangent cones and V
nonnegative on the v,s cones are sufficient. This is precisely
`Crosses`; `Triangle` requires such a V for all parameters above.

### Proposed certificate for the remaining quantifiers (outside Lean)

The small data file [six_triangle.json](scripts/six_triangle.json)
contains **integers only** as numerical data. The two polynomial
matrices M (9 by 9, labels V) and N (10 by 10, labels U) are
entrywise nonnegative on the triangle. Set

    p=(1−t)/(19/25),  q=(t−k)/(19/25),  w=(k−6/25)/(19/25).

They are nonnegative and sum to 1 since h(6/25)²<32; p>0. For each
of 55 entries the six integers divided by D multiply the basis

    p², 2pw, w², 2pq, 2qw, q².

All omitted entries are zero. Take F=L(v)ᵀ M L(s) and G=H(t)ᵀ N H(k).
It remains to show V−F and U−G entrywise nonnegative. Put
E_t=L(v)C_t and E_k=L(s)C_k. Expanding `pin` and using
(R C_t)_c=−8r_t gives

    u = a(t)−L(s)ᵀ Mᵀ E_t,     y = a(k)−λRᵀe/4−L(v)ᵀ M E_k,
    δ = a(t)ᵀC_k−E_tᵀ M E_k,
    V−F = (euᵀ + yeᵀ)/8 − δeeᵀ/64.

Only 11 entries survive here, so there are 36+11=47 tests.

**Separated variables.** Each entry is a convex combination over
the six basis terms above, replacing M,N by their respective
constant control matrices. For each term it is bilinear in

    Z(t) = (1,t,v,A_t,B_t,(E_t)₈,(E_t)₉,1/r_t,t/r_t)ᵀ

and the first seven coordinates of Z(k) (one-based indices).
Indeed E_t starts with C_t followed by zero, and

    r_k = 2A_k−B_k/15+14/5+2k/5,
    r_k s = 31A_k+26k/5+46−16r_k.

These identities give exactly the λ expression in the checker.
The first coordinates homogenize all constants. Evaluating at pairs
of coordinate vectors recovers the 9 by 7 coefficient matrices
T_{i,b}, for test i and control b. All 282 entrywise absolute
sums are at most 19; the largest is 2836900267/155000000.

**Rational enclosure.** For x=(1−t)/(19/25) let Π_i(t) be the
degree-four univariate Bernstein polynomial in x with controls
row i of the JSON field Q (here i=0,…,8, unrelated to the score
matrix). The checker proves Π₀>0 and, writing ε=1/32000,

    |Z_i(t)−Π_i(t)/Π₀(t)| ≤ ε x,   |Z_i|, |Π_i/Π₀| ≤ 2.

Here is why its univariate checks suffice. Put g=v/d. Then

    h(t) g (15 + 15dg + d²g²) = 31+16t+t²

by the complementary price equation, strictly increasing on g≥0.
Bracket g by 1/10+d(J(x) ± 1/200000000) using the rational quartic
J in the script. Its denominator and the lower bracket are positive;
substitution gives opposite signs on [0,1]. From the same equation

    A_t = (5 h(t)g−t²−10t−5)/(5t),
    B_t = d²(1−h(t)g³)/t.

A increases with g, B decreases. The checker verifies A_lower≥0
and r_lower>0. Substitute these intervals with the appropriate
signs in the two remaining rows of E_t and the reciprocal terms.
The script certifies the two enclosure inequalities coordinate by
coordinate after clearing positive denominators. For a polynomial
Σ a_j x^j, the coefficients tested are Σ_{j≤i} a_j binom(N−j,i−j),
i=0,…,N. They multiply x^i(1−x)^(N−i). Nonnegativity suffices;
when strict positivity is required both endpoint controls are positive.
The bound by two follows from the raw coordinate control ratios.

**Bivariate sign check.** Replacing both Z vectors by Π/Π₀ costs
at most 2·19·ε(p+(p+q)) < (2p+q)/760 per test by telescoping the
two factors. The exact integer convolution in the checker verifies
every ordinary monomial coefficient of

    Σ_b basis_b Π(t)ᵀ T_{i,b} Π(k)
       − (2p+q)(p+q+w) Π₀(t) Π₀(k)/760,

using the first seven entries on the right. Homogenize by
x_t=p, 1−x_t=q+w, x_k=p+q, 1−x_k=w. All 47·66=3,102 coefficients
of degree ten are nonnegative, just three are zero, and all 47
p¹⁰ coefficients are positive. This would give strict positivity
of all residuals on the required domain. In particular vanishing
of the deficit would force X=0 or Ȳ=0. This last claim and its
translation to equality conditions are **not yet** Lean results.

### Recovery

    lake build
    lake env lean FormalResearch/Audit.lean
    python3 scripts/check_imports.py
    lake env leanchecker --fresh FormalResearch
    python3 -B scripts/check_six_triangle.py

Local Lean results: 3,157 jobs; 1,565 named checks, only propext,
Classical.choice, Quot.sound; fresh replay, imports and prohibited
token scan passed. [check_six_triangle.py](scripts/check_six_triangle.py)
requires SymPy. 44 univariate numerator/denominator checks, maximum
degree 74, and the 3,102 coefficients above passed. Dropping all V
products gives a rejected certificate (second U residual); this
is a negative control, not a counterexample to the inequality.
The LP that suggested the data is not needed to replay the checks.
Next: prove the enclosures and the rational matrix convolution in
Lean, then eliminate `Triangle` and transfer sharpness to the
reciprocal Petz region. This is one order only, not a real-order
or unrestricted-parameter claim.

## Kernel certificate, I: packing and the full continuous lift error

**Status.** The one-dimensional approximation step is now entirely
in Lean, including a proof of the digit evaluator itself. This is
progress toward `Triangle`, not a discharge of that hypothesis yet.
The earlier quartic approximation remains a separate reproducible
witness; the kernel route uses *sextics* to allow a looser and
simpler error estimate in the two-variable step.

* [PackedDigit](FormalResearch/Quantum/PackedDigit.lean) through
  [PackedForm](FormalResearch/Quantum/PackedForm.lean) prove a
  signed-coefficient test. For a finite list of terms (i,c), pack
  Σ c B^i with 2 Σ |c| < B. Any negative coefficient after grouping
  at the lowest position would force its residue into the upper
  half. Strip the lowest digit, divide by B and induct. The real
  evaluation is therefore nonnegative for **any** nonnegative
  assignment to exponent positions. Products encode the bivariate
  powers X^a Y^b at index a+rb; a separate bound ensures a<r,
  so positions add without wrap. The potentially enormous formal
  lists occur only as existential witnesses; only sums, sizes,
  degree bounds and digit tests are reduced.
* [PackedChart](FormalResearch/Quantum/PackedChart.lean) uses
  kernel integer reduction on the explicit homogeneous sextics
  (`chart`) and the earlier quartic root bracket. Specifically
  `equation_test`, `A_test`, `ratio_test`, `gNumerators`,
  `error_test`, and `shade_both` in SixLiftOrder. Width 64 and
  B=2^512 are **checked** to suffice; the formal real argument
  does not depend on an external polynomial library.
* [SixBracket](FormalResearch/Quantum/SixBracket.lean) through
  [SixCard](FormalResearch/Quantum/SixCard.lean) connect the
  tests to the true implicit complementary price root, its cap,
  the two mixed rows (opposite interval endpoints where needed),
  and both reciprocal coordinates. `chart_data` proves that for
  z=a/(a+b)=(1−t)/(19/25) with a≥0, b>0, the nine lifts satisfy

      Π₀(a,b)>0,   |Z_i(t)| ≤ 2,   |Π_i(a,b)| ≤ 2Π₀(a,b),
      1500000 (a+b) |Π_i(a,b)−Π₀(a,b) Z_i(t)| ≤ a Π₀(a,b).

* [SixLens](FormalResearch/Quantum/SixLens.lean) `makeLens`
  realizes both certificates for the complete required triangle,
  including t=k. Put X=(t−k)/(1−t), Y=(k−6/25)/(1−t).
  Use (a,b)=(1,X+Y) on the left and (1+X,Y) on the right.
  Thus both absolute approximation errors after normalization
  are bounded by (2+X)/(1500000 (1+X+Y)).

Local Lean: `lake build` (3,169 jobs), `lake env lean
FormalResearch/Audit.lean` (1,645 named checks; only propext,
Classical.choice, Quot.sound), imports, prohibited-token scan
and `lake env leanchecker --fresh FormalResearch`. Additional check:

    python3 -B scripts/check_six_chart.py

SymPy reads the sextics directly from the Lean file. All 44
univariate tests pass (maximum degree 34), and the previous 55
products work with these new lifts too: all 5,640 degree-fourteen
coefficients pass with charge (2p+q)/1000. The independent quartic
checker still reproduces all 3,102 signs and rejects the broken
control. Next: propagate analytic errors through the two bilinear
forms, verify each signed residual in the kernel, then connect
those signs to the general matrix inequality.

## Kernel certificate, II: full HGT (V.15) at order six

**The triangle hypothesis is now discharged.** This supersedes
the domain and status restrictions in the two previous checkpoints.
For [Hirche–Guan–Tomamichel, arXiv:2305.02589v1](https://arxiv.org/abs/2305.02589v1),
p. 7, Conjecture V.5, (V.15), at **α=6**, both inequalities hold
for all finite binary classical–quantum states under the stated
independence and normalization. No commutation, spectral, rank,
purity, input-class or entropy-region restriction. No statement
here about the other real orders or priority.

* [SixFull](FormalResearch/Quantum/SixFull.lean)
  `hgt_V5_six` uses the physical fair-bit inputs and explicit
  independent XOR blocks. `full_bound` even allows arbitrary priors,
  including zero-weight branches. In nats put L=ln 2, H and G the
  two sandwiched down-arrow conditional Rényi entropies, Z the same
  entropy for the output parity conditional on both side registers.
  Let b(u)=−ln(u⁶+(1−u)⁶)/5, i=b⁻¹ on [0,½], u∗v=u+v−2uv. Then

      H+G ≤ L ⇒ Z ≥ b(i(H)∗i(G)),
      H+G ≥ L ⇒ Z ≥ H+G−L+b(i(L−H)∗i(L−G)).

  `hgt_V5_six_minimum` proves the exact minimum at **each**
  prescribed (H,G) in the full square. Fair qubit inputs attain it
  against even arbitrary-dimensional arbitrary-prior competitors.
* [PetzSixFull](FormalResearch/Quantum/PetzSixFull.lean)
  `hgt_V_17_full_six` proves the corresponding Petz up-arrow
  **1/6** upper bound for the CNOT expression in (V.17), via the
  already proved finite-state match and chain rule. As before this
  is an implication of (V.15), not a claim that the source prints
  this additional scalar conjecture separately.
  `sandwiched_full_six_region`, `petz_full_six_region` and both
  `*_full_six_compression` give exact iff scalar regions between
  the two extremal expressions. Every attainable triple can be
  realized with fair bits and side registers of dimensions **3,2**.
  This preserves three entropy numbers, not channel equivalence.

### Proof of the remaining two-variable signs

[Sparse nets](FormalResearch/Quantum/SixMultipliers.lean) encode
the same 55 products as the independent witness. In the coordinates
of `Lens`, write S=1+X+Y and E=(2+X)/(1500000 S). For a real
quantity r and chart denominator D, the kernel maintains

    |r| ≤ m,   |model| ≤ m D,   |model − rD| ≤ e D E.

The lift leaves have (m,e)=(2,1); the exact nonnegative triangular
weight polynomials have (largest control,0). Addition sums the two
budgets. Multiplication uses (m₁m₂,e₁m₂+m₁e₂), by subtracting one
factor at a time. See [SixNearVal](FormalResearch/Quantum/SixNearVal.lean)
and [SixInk](FormalResearch/Quantum/SixInk.lean). The final
denominator is the product of the two chart denominators and S².

[SixEngineReal](FormalResearch/Quantum/SixEngineReal.lean)
`change_real` and `loss_real` prove the encoded quantities are
**exactly** n times the tested entries of V−F and U−G respectively.
Here n=64·18600·10¹² for V−F, and 32·75² times as much for U−G.
The code clears the denominators of the spin (75), metric (120),
wedge (62), two rows (100 each) and interpolation controls (10⁸).
[SixSign](FormalResearch/Quantum/SixSign.lean) `Ink.positive`
uses two checked facts:

    e < 1500 n,    1000 S model − (2+X)nD ≥ 0.

The strict inequality pays for the **whole** approximation error.
The polynomial on the right is tested at radix 16 with B=2^224
by the proved packed evaluator, not by inspecting sampled values.
[SixTests](FormalResearch/Quantum/SixTests.lean) checks every
entry: the third row and column of V−F (11 distinct entries)
and all 36 entries of U−G. Off the third row/column the former
vanishes by the exact pin identity. [SixBasis](FormalResearch/Quantum/SixBasis.lean)
and [SixCertified](FormalResearch/Quantum/SixCertified.lean)
lift those facts to all nonnegative offsets, then to the two
tangent cones, proving `triangle_certificate : Triangle` with
no hypotheses. In particular `rotated_positive` is strict when
both offsets are nonzero.

### Reproduce

    lake build
    lake env lean FormalResearch/Audit.lean
    python3 scripts/check_imports.py
    lake env leanchecker --fresh FormalResearch
    python3 -B scripts/check_six_chart.py
    python3 -B scripts/check_six_triangle.py
    OPENBLAS_NUM_THREADS=1 python3 -B scripts/check_six_full.py

Local Lean: 3,184 jobs, 1,727 named checks, only propext,
Classical.choice, Quot.sound. Fresh replay, imports and prohibited
token scan passed. Independent SymPy controls: both the original
quartic and new sextic signs pass. NumPy: [check_six_full.py](scripts/check_six_full.py)
checks 200 XOR and 200 independently evaluated full CNOT examples
outside the same halves and the old one-input classes. Each picture
has 100 fair and 100 biased examples and exercises both branches.
All are strictly inside the band. Reconstructing the six entropy
numbers with fair 3-by-2 witnesses errs by <10⁻¹⁵ in this run.
At eight noncentral seam points both predicted shapes attain the
same bound, but mixing the two types costs at least 0.00220 nats
on these controls. These finite checks are not part of the proof.
Next target: all attaining shapes in the straddling domain.

## Order-six rigidity on the entire square

The crossing cases are now included. In the notation above,
[SixRigidity](FormalResearch/Quantum/SixRigidity.lean)
`full_rigidity` says the lower envelope is attained **iff**

1. H or G is 0 or L; or
2. H+G ≤ L and both inputs have the direct shape; or
3. H+G ≥ L and both inputs have the reflected shape.

In the interior on H+G=L this is a union of two **pair** tests,
not an independent choice of shape per input. The theorems
`direct_sharp` and `reverse_sharp` give the individual branches.
All of these statements allow arbitrary finite dimensions and priors.

Here are concrete tests. Write Bal(A,B,t) for AB=BA and B²=t A².
For the direct test take A=P+Q, B=P−Q and t=pick(p), with
p=32 exp(−5H) and pick the inverse of 1+15t+15t²+t³ on [0,1].
Equivalently one can use the sandwiched total and bias A,B of the
sixth-order calculation. For the reflected test use those sandwiched
A,B; put X=A+B, Y=A−B. Test

    Bal(diag(X,Y), [[0,√X√Y],[√Y√X,0]], pick(32/p)).

The common positive normalization in the doubled matrices is immaterial.

**Why no additional minimizers?**
[SixCrossSharp](FormalResearch/Quantum/SixCrossSharp.lean)
uses the strict residual in the rotated part of the proof.
With both prices interior and t ≥ k > midpoint, zero deficit
forces the first commutator coordinate to vanish, or the second
reflected offset to vanish. In the latter case its original
commutator coordinate is positive; unless t=k, the wedge term
would force the first commutator to vanish anyway. This gives
one commuting input in the appropriate picture.
[SixCritical](FormalResearch/Quantum/SixCritical.lean)
uses the one-input rigidity theorem twice, with the exact seam
price exchange p ↔ 32/p. The same-half result closes the rest
of the interior. [SixFaces](FormalResearch/Quantum/SixFaces.lean)
uses the opposite erasure bound to settle the degenerate faces.

**Petz, reciprocal order 1/6.**
[PetzSixRigidity](FormalResearch/Quantum/PetzSixRigidity.lean)
`hgt_V_17_six_iff` gives the same alternatives directly on the
given Petz states, not via a quantified change of channel. Use the
normalized sixth roots U,V (`first`, `second`) and
c=Tr[(P^(1/6)+Q^(1/6))⁶]. The direct test is
Bal(U+V,U−V,pick(32/c)); the reflected test uses X=2U, Y=2V
and pick(c) in the displayed block formula.
[PetzSixMaximum](FormalResearch/Quantum/PetzSixMaximum.lean)
`hgt_V_17_six_maximum` proves that at every H,G∈[0,L]
fair **qubits** jointly attain the maximum against all competitors.

Reproduce with the Lean commands above (3,192 jobs, 1,754 named
checks). Also run

    OPENBLAS_NUM_THREADS=1 python3 -B scripts/check_petz_sharp.py

The independent reciprocal-order matrix iff control now includes
six. The 3,025 pairs include erasures, fair qubits of both types,
biased one-dimensional inputs and rotated complex pure pairs.
980 predicted equalities (max absolute error <1.3·10⁻¹⁵),
2,045 strict cases (min slack >0.000143 nats). The previous
rank-threshold negative control remains active. No numerical
conclusion is used in Lean. No claim for all real orders.

## HGT (V.15), order seven: exact attainable regions and equality

Stacked on [the order-six proof](https://github.com/mingulov/formal-research/commit/11b320c8d5534a70052c61120533d13a4702d7ff).
Source: [Hirche, Guan and Tomamichel v1, Conjecture V.5, (V.15)](https://arxiv.org/pdf/2305.02589v1#page=7).
Use the same pinned dependencies and the sandwiched down-arrow definition
(IV.1). All entropies are in nats. Independent normalized binary CQ inputs,
finite complex matrices, all ranks and priors; in particular this includes
the paper's equiprobable bit convention.

**Unconditional theorem.** In namespace FormalResearch.Quantum.Renyi.Lower.Seven,
[SevenFull](FormalResearch/Quantum/SevenFull.lean)
`hgt_V5_seven` proves both inclusive inequalities for the fair case;
`full_bound` also covers arbitrary priors. For H,G the input entropies,
Z the XOR entropy and L=ln 2, the conclusions are

    H+G ≤ L ⇒ Z ≥ B(H,G),
    H+G ≥ L ⇒ Z ≥ H+G−L+B(L−H,L−G),

where B(H,G) is bin(inv(H) ∗ inv(G)), bin(r)=−ln(r⁷+(1−r)⁷)/6,
inv is its checked inverse on [0,1/2], and r∗s=r+s−2rs.
[SevenMinimum](FormalResearch/Quantum/SevenMinimum.lean)
`hgt_V5_seven_minimum` proves that **fair qubits attain the minimum**
at every H,G in [0,L], compared with all finite competitors. The two
expressions agree on H+G=L.

[PetzSevenFull](FormalResearch/Quantum/PetzSevenFull.lean)
`hgt_V_17_full_seven` gives the corresponding upper bound for
reciprocal-order 1/7 Petz CNOT. In the notation of (V.17), J=H+G−Z.
This is a consequence of the proved chain rule and the order-seven
inequality, not a separately printed scalar conjecture.
[PetzSevenMaximum](FormalResearch/Quantum/PetzSevenMaximum.lean)
`hgt_V_17_seven_maximum` proves fair qubit attainment for J.
The swapping involutions on those witnesses justify transporting
fairness between the two pictures.

`sandwiched_full_seven_region` and `petz_full_seven_region` give
exact iff descriptions: the two bounds above, input ranges and
the opposite erasure endpoint suffice. The accompanying
`sandwiched_full_seven_compression` and `petz_full_seven_compression`
prove every attainable entropy triple has fair witnesses with
side dimensions three and two. This does not assert equivalence
of the original channels.

### What the kernel has established

Use the normalized sandwiched total and bias A,B, so Tr(A⁷)=1
and A±B are PSD. Set p=64 exp(−6H)=Tr((A+B)⁷+(A−B)⁷)/2.
The real profile in [SevenSpectrum](FormalResearch/Quantum/SevenSpectrum.lean)
is (1,a,b,c,d,e,f,g,q,i), the last nine entries from the trace words

    AAAAABB, AAAABAB, AAABAAB, AAABBBB, AABABBB, AABBABB, ABABABB, ABBBBBB, AABABBB.

Take real parts except for i, which is an **imaginary** part. Two profiles
pair by weights (1,7,7,7,7,14,7,7,7,−14) to give the actual XOR price.
Dropping the phase would discard a potentially adverse term.
[SevenWalsh](FormalResearch/Quantum/SevenWalsh.lean) proves that the
normalized block dual acts by an integer matrix D divided by p. In particular
the new phase is 8i/p. The kernel checks D²=64I and its pairing identity.
Prices (p,p′,r) transform to (64/p,64/p′,64r/(pp′)). This exchanges
branches; no operational duality theorem is assumed.

For h(t)=1+21t+35t²+7t³, choose p=h(t), 0≤t≤1. At that price the seven offsets are

    X=(t−(a+b+c)/3, q−t³, a+b−2c, a−3b+2c, d−2e+g, d−f, f−g).

[SevenWindow](FormalResearch/Quantum/SevenWindow.lean) `Side.window`
proves the thirteen linear inequalities H(t)X≥0 in `Tangent` and
2|i|≤X.f+X.g, and the same tests at the complementary parameter v
with h(t)h(v)=64. The rows use seven coordinate signs, two fixed
Gram inequalities and four parameter-dependent ones. In particular,
[SevenPhaseCost](FormalResearch/Quantum/SevenPhaseCost.lean)
uses a complex weighted Gram test for each sign. `Triangle` asks:
when 3/13≤t<1, k≤t, h(t)h(v)=h(k)h(s)=64 with all parameters in
[0,1], must the pairing of **any** two window profiles (t,v),(s,k)
be ≤ h(ts)? The reduction above handles t=1 separately.

### The signed crossing reduction

[The rational checker](scripts/check_seven_triangle.py) and
[integer data](scripts/seven_triangle.json) supply a reproducible
route. The following reduction is now kernel checked. Set W(t)=t(1−t),
f(t)=(3+5t+t²)(3+t)² and rₜ=64f(t)/(h(t)f(v)). For each side let

    Aₜ=(rₜ(6+v)−8t−24)/9,    Bₜ=(rₜ(3+8v)+8t−24)/9,
    Cₜ=(Aₜ,Bₜ,16,16t,4(1−t),0,4(1−t)).

Write R=SPIN in the checker. The reflected offset multiplied
by p is X̄=RX+W(t)Cₜ. Write Tₜ(Y)=21Y.a+7tY.b. The correction
λ=(Tₜ(Cₖ)−Tₖ(Cₜ))/(4rₜ) is nonnegative for k≤t and positive for k<t. In
[SevenSecant](FormalResearch/Quantum/SevenSecant.lean) the complementary
parameters satisfy (1+8t)(1+8v)≤9. The matched secant slopes
(32t²+12t+1)/(32t²+16t+6) at t and v therefore sum to at most one,
which yields rₜ≤rₖ for k≤t. [SevenWedge](FormalResearch/Quantum/SevenWedge.lean)
uses this to certify the sign of λ.
Pin the margins of V to V(Cₜ,Y)=Tₜ(Y) and
V(X,Cₖ)=Tₖ(X)−λ(RX).c/4, using the c row and column. The partner is

    U(X,Y)=−(score(X,RY)+λ X.c (RY).c+V(RX,RY))/64.

The target deficit then decomposes as
U(X,Ȳ)+V(X̄,Y)+λ X.c Y.c+14ij. Both forms dominate
7(X.f+X.g)(Y.f+Y.g)/32 on the relevant tangent cones: each
pays 7|ij| because one phase transforms by a factor of eight.
[SevenCross](FormalResearch/Quantum/SevenCross.lean) checks the identity
and payment argument; [SevenPin](FormalResearch/Quantum/SevenPin.lean)
checks the margin construction and `triangle_of_crosses`.

### Kernel-checked certificate

The proof subtracts that payment and a nonnegative combination
of products of tangent rows. This leaves 49 entries for U and
only the 13 changed entries for V.

The lifts (1,t,v,Aₜ,Bₜ,tv,vAₜ,1/rₜ,t/rₜ), truncated to the first
seven on the right, make each residual bilinear. Parameterize by
z=4t/(1+3t), w=4k/(1+3k). [SevenChart](FormalResearch/Quantum/SevenChart.lean)
and [SevenCard](FormalResearch/Quantum/SevenCard.lean) bound each
component error of the shared degree-12 rational model by
z(1−z)/(5·10⁸), likewise at w, using a tighter degree-10
bracket for the implicit root. The packed sign algorithm from
the order-six proof runs with base 2^832, radix 128 and sixteen
degrees of elevation for the lift-error tests.

[SevenMultipliers](FormalResearch/Quantum/SevenMultipliers.lean)
lists 122 tangent-row products with quadratic Bernstein controls in
(1−z,z−w,w). Four more products on each side handle the phase payment.
[SevenEngineReal](FormalResearch/Quantum/SevenEngineReal.lean)
proves that the two encoded integer expressions are the intended
residuals up to explicit strictly positive scales.

Here are the reserves for approximation errors. Charge each entry of U
by (2z+w−1)/10000 and V by (2−z−w)/10000. Both are positive since
z≥6/11 and z<1. The error budget for a single coordinate is
min(2−z−w,3(2z+w−1))/(5·10⁸), covering each of the two error bounds.
The proof propagates size and absolute error through all operations,
including the margin correction, **without** assuming independent
errors. [SevenSign](FormalResearch/Quantum/SevenSign.lean) checks
the degree-27 polynomial sign after the charge and the strict gap
test; the packed base is 2^320, radix 28.
[SevenTests](FormalResearch/Quantum/SevenTests.lean) reduces every
test by kernel integer arithmetic. [SevenCertified](FormalResearch/Quantum/SevenCertified.lean)
`triangle_certificate : Triangle` concludes from the 62 signs,
including strict positivity of U above the phase cost on nonzero
pairs of tangent offsets. This discharges the only extra premise of
[SevenTriangle](FormalResearch/Quantum/SevenTriangle.lean). Neither
the external checker, the JSON data nor numerical approximations
are trusted.

### Exactly which inputs attain the bound?

[SevenRigidity](FormalResearch/Quantum/SevenRigidity.lean)
`full_rigidity` is an iff for the actual inputs, not merely a supply of
examples. It needs no rank, prior or commutativity premise. Define

    balanced(A,B,t) : AB = BA and B² = t A².

A direct input at price p means balanced(P+Q,P−Q,pick(p)), with P,Q
its two original subnormalized branches. A reflected input means
balanced(A′,B′,pick(64/p)) on the normalized doubled Gram coordinates
from [SevenDual](FormalResearch/Quantum/SevenDual.lean). Then either
input entropy at 0 or L suffices. Otherwise the minimum is attained iff

* H+G ≤ L and **both** inputs are direct, or
* H+G ≥ L and **both** inputs are reflected.

On the seam these alternatives form a union, not permission to mix
types. `direct_sharp` and `reverse_sharp` give the inclusive branch
versions separately. [PetzSevenRigidity](FormalResearch/Quantum/PetzSevenRigidity.lean)
`hgt_V_17_seven_iff` gives the equivalent maximizing criterion directly
on the seventh roots of the original Petz branches via `Shape` and
`DoubleShape`, without having to obtain a down-arrow state first.

Proof checkpoints: [SevenPinned](FormalResearch/Quantum/SevenPinned.lean)
makes the low-side correction strict when the relevant third offset
is positive and the other vector is nonzero. The high-side correction
is strict on any two nonzero offsets. In the interior, zero direct
offset forces positive third reflected offset and conversely.
[SevenCritical](FormalResearch/Quantum/SevenCritical.lean)
`Lens.equality` combines these facts with both phase charges and strict
positivity of the wedge away from the seam. The alternatives are two
vanishing direct offsets or, only on the seam, two vanishing reflected
offsets. [SevenFaces](FormalResearch/Quantum/SevenFaces.lean) supplies
both converses and the degenerate faces. [SevenBalanced](FormalResearch/Quantum/SevenBalanced.lean)
uses a weighted square with test A(B²−t A²) and removes the weight by
positivity of A±B. This step covers singular matrices.

### Recovery

    lake build
    lake env lean FormalResearch/Audit.lean
    python3 scripts/check_imports.py
    lake env leanchecker --fresh FormalResearch
    python3 -B scripts/check_seven_triangle.py
    OPENBLAS_NUM_THREADS=1 python3 -B scripts/check_seven_full.py
    OPENBLAS_NUM_THREADS=1 python3 -B scripts/check_petz_sharp.py

Local Lean: 3,253 jobs, 2,072 named checks (propext, Classical.choice,
Quot.sound only), import and prohibited-token checks and fresh kernel
replay passed.

The independent SymPy control verifies the univariate enclosures at
both precisions (25 tests each), and 23,436 homogeneous degree-26
coefficient signs including 7 zeros. Its alternative error argument
uses a maximum residual coefficient 1-norm <24. Negative control
deleting the tangent products failed at residual 1, as intended.
[The direct NumPy control](scripts/check_seven_full.py) uses 200 XOR
and 200 independent CNOT qubit cases with both entropies on opposite
sides of L/2; each picture includes fair and biased inputs and both
branches. At 8 noncentral seam points, mixing minimizing types costs
at least 0.00295 nats. Another 240 qutrit pairs give 120 phase products
of either sign, related by complex conjugating only one experiment.
Dropping the phase changes the predicted price by up to 4.26·10⁻⁸;
the signed expression agrees with a separate full-matrix calculation.
Small-witness entropy error was below 10⁻¹⁵ in all 640 controls.
These are finite diagnostics, not the proof.

[Independent Petz checks](scripts/check_petz_sharp.py) compare the
matrix tests against direct calculations of the CNOT objective. At
m=7 the 55×55 grid includes biased scalars and rotated complex
noncommuting qubits. All 980 predicted equalities matched (largest
absolute gap <10⁻¹⁵); all 2,045 predicted strict cases were separated
by >0.00043 nats. The script retains lower-order controls.
No all-order or priority claim.
