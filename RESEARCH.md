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
| Tight-cycle density, two-sided exponent | [#17](https://github.com/mingulov/impwaf/pull/17), BRIDGE + SCANS §3 + FLUX | Two-sided bounds for simple hosts; improved constants, finite witnesses and leading term; upper bound also for product laws |
| Partite path count and bounded-degree Sidorenko exponent | [#17](https://github.com/mingulov/impwaf/pull/17), PATHS | Theorem checked, including the partite domain of Lee’s Problem 6.3 |
| Ordinary vs composable pattern counting | [#17](https://github.com/mingulov/impwaf/pull/17) | Not started |
| Positive indecomposable tensor square | [#18](https://github.com/mingulov/impwaf/pull/18), QUBIT_QUTRIT.md | Not started |
| Binary information combining | #18, ERASURE.md | Not started |
| Qubit capacity horizon | #18, QUANTUM_HORIZON.md | Not started |
| Fisher information and secret key | #18, FISHER_KEY.md | Not started |
| Secret key at rank ≤4 | #18, RANK_FOUR.md | Not started |

Initial lemma: FormalResearch.Discrete.positive_left_of_shortest_split captures only the local positive-score argument in linear.md (#15), not the full cut certificate, algorithm or complexity claim.

For each future proof record the original commit, exact declaration and statement mapping, missing lemmas, check results, and remaining gaps. Status: not started / counterexample / conditional / lemma checked / theorem checked / independently reviewed.

## Linear final checks at all odd lengths

Continuation of [the nine-point results](https://github.com/mingulov/formal-research/commit/302441ab2c21848be074f0d53b8a23b393e6ad20).
Take n=3ℓ, b=n−1 and K of order 3^(2s), s≥1. Keep every nonmultiple
of three among X,…,X^(n−2), then append any t ternary linear
readings of X^b. As above, safety means no list of n distinct field
elements returns. For odd ℓ:

* A **single** choice of final projection of width s works for
  every odd ℓ over this K.
* If b divides 3^(2s)−1, every safe projection satisfies

      s − ⌊log₃(3ℓ−2)⌋ ≤ t.

  Thus the half-field rate is sharp up to a constant along an
  unbounded arithmetic progression for every fixed odd ℓ. This
  includes an existence theorem for the fields and tests along
  the progression; no asymptotic bound outside the stated
  divisibility condition is asserted.
* If b divides 3^s+1 the minimum is **exactly s**. In particular
  this holds for ℓ=(9^a+1)/2 and s=(2a+1)(2j+1), a,j≥0. The first
  nontrivial instance is ℓ=5, s=3, hence fifteen points over F₇₂₉.

See [`orbit_common`, `orbit_window`, `orbit_exact`, `orbit_family`,
`orbit_cofinal`](FormalResearch/Discrete/PackedOrbitWindow.lean).
The earlier ℓ=3 argument is stronger at that length: it also
handles cases when the subfield condition fails. These results
concern linear readings and the no-distinct-return requirement,
not a global optimum for arbitrary trigger laws.

### The obstruction

The configuration zero together with all b-th roots of unity
has zero moments through n−2, by summing geometric progressions.
After scaling by z≠0, its last moment is −z^b since n=0 in K.
Consequently the kernel A of any safe test misses H, the group
of nonzero b-th powers. We have |H|=(q−1)/b for q=|K|. See
[the cyclic group](FormalResearch/Discrete/PackedOrbitPowers.lean),
[the configuration](FormalResearch/Discrete/PackedOrbitList.lean)
and [the return test](FormalResearch/Discrete/PackedOrbitSafe.lean).

If b divides 3^s+1 then H contains the multiplicative group of
the subfield F of size 3^s. Indeed every such element raised to
(q−1)/b is one, so is a b-th power. Thus the projection is
injective on F, forcing t≥s. See
[`orbit_subfield`](FormalResearch/Discrete/PackedOrbitLift.lean).

### A variance proof with no character sums

Write h=|H| and m=|A|. For the centered indicator
g(z)=q·1_A(z)−m, consider ∑_{x∈H} g(v+ux) as (u,v) ranges
over K². Different x produce orthogonal terms because the two
evaluations determine the affine map uniquely. Hence

    ∑_{u,v} (∑_{x∈H} g(v+ux))² = h q² m(q−m).

At each of the hm choices (u,v)∈H×A, every summand is −m,
since A−A=A misses H·H=H. Keeping just these terms shows
h²m² ≤ q²(q−m). Substitution of h gives m² < b² q (separate
m=1; otherwise q(q−m)<(q−1)²). Since q≤m·3^t this proves
3^s < b·3^t. See [orthogonality](FormalResearch/Discrete/PackedOrbitVariance.lean),
[incidence](FormalResearch/Discrete/PackedOrbitIncidence.lean)
and [the finite bound](FormalResearch/Discrete/PackedOrbitAlmost.lean).

### Checks and recovery

`python3 -B scripts/check_orbit.py` independently checks five
exact energy identities over F₈₁, the failure of subfield
containment there at ℓ=3, all 728 scaled fifteen-point lists
over F₇₂₉ (52 slopes, all 26 subfield units covered), and 576
cases of the explicit progression with 24 negative controls.

Eight modules passed the pinned `lake build` (2,729 jobs),
`lake env lean FormalResearch/Audit.lean` (606 named checks, one
with no dependencies and all others within propext, Classical.choice
and Quot.sound), the proof-token scan, `python3 -B scripts/check_imports.py`
and `lake env leanchecker --fresh FormalResearch`. No priority claim.

## The same threshold for arbitrary degree-five side checks

Continuation of [the linear projection theorem](https://github.com/mingulov/formal-research/commit/332bd2120c3b60962009a845d41a30a27540f2bc).
Let K have order 3^k and expand X,X²,X⁴,X⁵,X⁷ in any fixed ternary
basis. Now append **arbitrary functions** f₁(X),…,fₜ(X) taking values
in the prime field. The checks are safe if no list of nine distinct
values has zero sum in the complete encoding. Degree at most d means
that every (d+1)-fold additive difference vanishes. In particular
this includes every ordinary ternary coordinate polynomial of
total degree at most d. These checks need not factor through X⁸.

* If all checks have degree at most five and k=2s with s≥2, the
  minimum t is exactly s. Degree four already attains the minimum.
* More generally, for degree bounds dᵢ, safety requires

      ∑ᵢ 2⌊max(dᵢ−2,0)/2⌋ ≥ k−1.

  Below this threshold **every prescribed affine line** in K
  is in a nine-point plane whose entries return.
* For k=4 the minimum is two even for completely unrestricted
  functions, with no degree cap. In every k≥4, one arbitrary
  scalar check misses some plane parallel to any prescribed
  direction. Without the degree cap this does not guarantee a
  particular affine line: the indicator of a point hits every
  plane through it.

See [`CheckSafe`, `grade_lower`, `grade_minimal`](FormalResearch/Discrete/PackedGradeSharp.lean)
and [`grade_unrestricted_bad`, `grade_four_minimal`](FormalResearch/Discrete/PackedGradeFree.lean).
These are sharpness results for excluding **every distinct return**
after the specified entries. They do not rule out better estimates
that tolerate sparse exceptions, nor are they upper bounds on
the hypergraph exponent.

### Why arbitrary quintics do not help

Fix a line a+⟨u⟩ with u≠0. Let v range over a complementary
(k−1)-space. The nine points a+iu+jv (i,j in the prime field)
automatically pass the five full-field tests, and are distinct
when v≠0. In each appended coordinate:

1. Summing along u is a translated second difference; it costs
   two degrees. Summing this expression at v,−v,0 gives an even
   function of v. An odd degree bound drops to the previous even
   one by reflection of iterated differences. Thus the plane sum
   has degree at most 2⌊max(dᵢ−2,0)/2⌋ and vanishes at v=0.
2. If the displayed total is <k−1, the indicator of all sums
   vanishing, obtained by multiplying one minus their squares,
   has degree <2(k−1). Its sum on the complement is zero **in
   the prime field**, by taking a second difference along each
   basis direction. Hence v=0 is not the only solution. This is
   the elementary finite-difference form of Chevalley–Warning.
3. Conversely, X⁸=X·X·X³·X³ has degree at most four by Frobenius.
   Reading the earlier quotient therefore attains s on 2s input
   coordinates.

Proof map: [degree calculus](FormalResearch/Discrete/PackedGradeBase.lean),
[line and reflection](FormalResearch/Discrete/PackedGradeTri.lean),
[cube sum](FormalResearch/Discrete/PackedGradeSum.lean),
[simultaneous zero](FormalResearch/Discrete/PackedGradeWarning.lean),
[arbitrary prescribed line](FormalResearch/Discrete/PackedGradePlane.lean).

### One unrestricted scalar cannot work above dimension three

Sum that scalar down each line in direction u. On the quotient
of dimension k−1 this gives a ternary function g. A zero-sum
nonconstant line for g lifts to a returning plane. Suppose there is
none. In a 3 by 3 grid (possibly degenerate), the sum of the
squares of the twelve line sums equals the square of the total:
each pair occurs once, and four copies of a site equal one modulo
three. Each parallel class contributes either three ones or three
zeros. Thus the grid total is zero. Summing over the four lines
through the origin shows Q(x)=g(x)+g(0)+g(−x) satisfies
Q(x+y)+Q(x−y)=−Q(x)−Q(y). The preceding two-color argument forces
a nonzero zero of Q when the quotient has more than nine points,
a contradiction. See [`grade_energy`, `grade_line`](FormalResearch/Discrete/PackedGradeLine.lean).

### Independent controls and recovery

`python3 -B scripts/check_grade.py` enumerates all 1,170 affine
planes of the four-dimensional ternary space, the 1,080 lines
and their incidences, checks the two-output construction and
34,560 prescribed-line cases for generated quintics. All 19,683
ternary functions on the two-dimensional space satisfy the
twelve-line identity; 162 avoid balanced lines, so the quotient
size restriction in the line lemma is necessary. These checks
do not enter the proof.

All eight modules passed pinned `lake build` (2,721 jobs),
`lake env lean FormalResearch/Audit.lean` (574 named checks, one
with no dependencies and the rest within propext, Classical.choice
and Quot.sound), the proof-token scan, `python3 -B scripts/check_imports.py`
and `lake env leanchecker --fresh FormalResearch`. No priority claim.

## Why the final half-field cannot be compressed further at ℓ=3

Continuation of [the odd-length projection](https://github.com/mingulov/formal-research/commit/5fdef2ec657edca9286b451579aa528f1824d97a).
Keep the first five field entries X,X²,X⁴,X⁵,X⁷ over
K=F_{3^(2s)}, s≥2, and append an arbitrary F₃-linear projection
of X⁸ to t ternary symbols. Call the test safe if **no list of
nine distinct values returns**. Then

* safety is equivalent to the kernel containing no nonzero square;
* the minimum possible output size t is exactly s, even if the
  projection is allowed to depend on the basis used for the first
  five entries.

This sharpness is for the given test and exclusion criterion, not
for arbitrary nonlinear encodings, laws with a few distinct returns,
or the hypergraph exponent itself.
See [`PlaneSafe`, `plane_safe_iff`](FormalResearch/Discrete/PackedPlaneSafe.lean)
and [`plane_minimal`](FormalResearch/Discrete/PackedPlaneRank.lean).

### All square slopes occur

1. The image of y↦y³−y has codimension one over F₃: the kernel
   is precisely the prime field. For any w in K the class of w x⁴
   modulo that image is a ternary quadratic form Q(x). It vanishes
   at some nonzero x since |K|>9.
2. The short isotropy argument needs only the parallelogram identity
   Q(a+b)+Q(a−b)=−Q(a)−Q(b). If only zero vanished, two points of
   the same nonzero color c, distinct up to sign, would color their
   sum and difference −c. Three such points x,y,z are impossible:
   y+x and z+x have color −c and their difference y−z also has
   color −c. These sums are distinct up to sign (otherwise y=z or
   y+z=x), a contradiction. Thus each nonzero color has at most
   four points. See [`plane_isotropic`](FormalResearch/Discrete/PackedPlaneColors.lean).
3. Write w x⁴=y³−y and put u=1/x, v=y/x. This gives
   u v³−u³ v=w. On the nine-point list
   0, ±u, ±v, ±(u+v), ±(u−v), the moments through degree seven
   vanish and the eighth moment is w². If w≠0 the slope identity
   proves injectivity. See [`plane_determinant`](FormalResearch/Discrete/PackedPlaneFrob.lean),
   [`plane_moments`, `plane_eighth`](FormalResearch/Discrete/PackedPlaneList.lean)
   and [`plane_bad`](FormalResearch/Discrete/PackedPlaneSafe.lean).
4. Conversely every injective return under the first five tests
   has nonzero square slope, by the signed product. If the kernel
   misses all nonzero squares, fix any nonsquare v: the two readings
   σ(x),σ(vx) determine x. Indeed for any nonzero difference one
   of that difference or its v-multiple is a square. Consequently
   |K|≤3^(2t), giving t≥s. The preceding subfield quotient attains s.

### Checks and recovery

`python3 -B scripts/check_plane.py` enumerated all 6,240 ordered
independent pairs over F₈₁, attaining 80 nonzero determinants and
40 square slopes. Of the 40, 130 and 40 subspaces in dimensions
one, two and three, the safe kernels numbered 20, five and zero
respectively. The five middle kernels here are exactly the tested
nonsquare twists; no general uniqueness assertion follows.

The five new modules passed the pinned `lake build` (2,713 cached
and built jobs), `lake env lean FormalResearch/Audit.lean`
(536 named checks, only propext, Classical.choice and Quot.sound),
proof-token scan, `python3 -B scripts/check_imports.py` and
`lake env leanchecker --fresh FormalResearch`. No priority claim.

## A half-field test for every odd number of rounds

Continuation of [the ternary vector construction](https://github.com/mingulov/formal-research/commit/e8dddf5809e0775fccf55fc848720877fec34b41).
For the same finite simple host definition of the exponent, all r≥3
and odd ℓ≥3 satisfy

    s(C_{rℓ}^(r)) − rℓ ≥ (r−2)/(8ℓ−2).

In particular **s(C₉⁽³⁾) ≥ 9+1/22**. This improves the length-uniform
coefficient at ℓ=3,5,7,9. Take the maximum with the previous bound;
no improvement in the limiting coefficient as ℓ grows is claimed.
The old (r−2)/(4ℓ−2) bound at ℓ≡2 mod 4 stays stronger.
See [`odd_moment_excess`, `tripled_rank`, `nonfour_excess`](FormalResearch/Discrete/PackedOddExcess.lean)
in `FormalResearch.Discrete.Tight.Packed`. The last theorem gives
the weaker common bound for every ℓ≥2 not divisible by four.
For every strictly smaller nonnegative correction, `odd_moment_witness`
produces an actual finite positive-density witness, with the parameters
chosen for that particular length and correction.

### Why half a field suffices

Set n=3ℓ. As before, take one uniform X in K and retain X^j for
1≤j≤n−2, 3∤j. Now K has order 3^(2s), s≥1. Adjoin only the
projection of X^(n−1) onto the quotient of K by vF, where F is
the subfield of order 3^s and v is any nonsquare in K.

1. For a zero-sum list, all power sums through n−2 vanish as
   before. The final sum C=∑ xᵢ^(n−1) equals
   ∏_{j≠i}(xᵢ−xⱼ) for **every** i: summing a monic polynomial
   of degree n−1 leaves just the leading term. Hence
   C^n=(−1)^binom(n,2) b², by pairing directed differences.
   Now n is odd and −1 is a square, so C is a square, including
   when the list already has a collision. See
   [`odd_leading`, `odd_slope`, `odd_square`](FormalResearch/Discrete/PackedOddSlope.lean).
2. Every element of F is a square in K by the finite-field
   power test. Thus the kernel vF contains no nonzero square.
   The projected test forces C=0, so a collision occurs. The
   quotient is over the prime field and costs exactly s ternary
   symbols, not 2s. See [`odd_projection`](FormalResearch/Discrete/PackedOddKernel.lean).
3. Apply the old interpolation argument to get at most ℓ distinct
   values. [`odd_return`, `odd_count`](FormalResearch/Discrete/PackedOddCount.lean)
   give at most |K|^ℓ ℓ^n returning lists. The total signal length
   is 2s(2ℓ−1)+s=s(4ℓ−1), so the normalized return probability
   is at most ℓ^n/3^s. [`odd_curve_bound`](FormalResearch/Discrete/PackedOddField.lean)
   builds the actual law. The existing `vector_host` and
   `odd_scale` absorb fixed overhead before converting the return
   saving to the exponent bound.

### Checks and scope

`python3 -B scripts/check_odd.py` rejects two shortcuts at each
of ℓ=3,5,7,9: using no extra test or using the untwisted subfield
as kernel. The counterexample is zero plus the (3ℓ−1)-st roots
of unity. Exhaustion of the 24,310 nine-multisets over F₉ yields
147,177 returning ordered lists after removing all 362,880
all-distinct permutations. Over F₈₁ the 130 distinct nine-sets
through zero passing the old test realize all 40 nonzero square
slopes. These computations are controls, not proof dependencies.

The five new modules passed the pinned `lake build` (2,708 cached
and built jobs), `lake env lean FormalResearch/Audit.lean`
(518 named checks, only propext, Classical.choice and Quot.sound),
proof-token scan, `python3 -B scripts/check_imports.py` and
`lake env leanchecker --fresh FormalResearch`. No priority claim.

## Correlated ternary triggers and a stronger short-cycle bound

For the same ordered densities and simple finite hosts as
[Lee, Def. 1.2](https://arxiv.org/pdf/2509.08680#page=2), the following
strengthens the [scalar packing](https://github.com/mingulov/formal-research/commit/66c998a01a405f4f9a5e6eadc13f2105e6438117)
at selected lengths. For r ≥ 3 and ℓ ≡ 2 mod 4,

    s(C_{rℓ}^(r)) − rℓ ≥ (r−2)/(4ℓ−2).

In particular, at the shortest length covered here,

    s(C_{2r}^(r)) ≥ 2r + (r−2)/6.

See [PackedShort](FormalResearch/Discrete/PackedShort.lean)
`moment_excess`, `doubled_rank`. At r=3, for instance, this gives
s(C₆⁽³⁾) ≥ 6+1/6. The earlier uniform bound still applies at every
length and is stronger for large ℓ. Use the maximum where both apply.
The new argument does not prove a matching upper bound, a uniform
linear host-size improvement over the entire range of lengths, or
attainment at the endpoint.

### Any vector law gives a test

Let t≥1 and draw B independently 3ℓ times from any distribution on
(F₃)^t. Write ρ = 3^t Pr[∑ B = 0]. Then for all r ≥ 3, ℓ ≥ 2,

    s(C_{rℓ}^(r)) − rℓ ≥ (r−2) (−log ρ) / (t log 9).

The sum here is a **vector sum**: components inside one B need
not be independent. [PackedCredit](FormalResearch/Discrete/PackedCredit.lean)
`credit`, `vector_witness`, `vector_excess` use the literal probability
in [PackedCurve](FormalResearch/Discrete/PackedCurve.lean) `volume`.
It is positive since a constant list of any support point returns.
Independent concatenation raises ρ to the corresponding power:
[PackedPower](FormalResearch/Discrete/PackedPower.lean)
`volume_pos`, `volume_power`.

Use t copies of each scalar bank, with uniform independent mask
components but jointly drawn trigger components. Projecting each
trigger to one coordinate leaves the old elimination proof unchanged.
Charge each full vector return just once, then charge the conditional
masks. At a=r−1, D=a(a−1)/2 the resulting two-bank price is

    ρ^(2D) / 9^(a² t).

The deterministic phase cap cancels the 9^(a² t), leaving allowance
ρ^((r−2)a) relative to the baseline on a·t ternary coordinate pairs.
See [PackedSpread](FormalResearch/Discrete/PackedSpread.lean)
`projected_returns`, `joint_price`;
[PackedLayer](FormalResearch/Discrete/PackedLayer.lean)
`joint_price_two`; [PackedVector](FormalResearch/Discrete/PackedVector.lean)
`vector_budget`. The finite chart theorem now accepts a whole-block
`Star.Budget`, without extracting roots. The original `Star.Gain`
statements remain special cases. In
[PackedAllowance](FormalResearch/Discrete/PackedAllowance.lean)
`vector_host`, `odd_scale`, the ID alphabet is fixed **after** the
dimension and law; the density and order guarantees here are for
each fixed length and strict correction separately.

### Dropping a power by a signed product

For n=3ℓ ≡ 2 mod 4, take K of order Q=3^k with k positive odd.
For a uniform X in K let B be the vector of powers X^j for
1≤j≤n−2, 3∤j, each expanded in any fixed ternary basis.
There are 2ℓ−1 field entries, so t=k(2ℓ−1).
A return forces all power sums through degree n−2 to vanish:
recover positive multiples of three by Frobenius, and degree zero
uses n=0 in K. See `curve_moments` and
[PackedField](FormalResearch/Discrete/PackedField.lean) `curve_bound`.

Here is a direct proof that every returning list has a collision.
For its entries xᵢ set Dᵢ=∏_{j≠i}(xᵢ−xⱼ). This is also the sum over
all list entries of the polynomial ∏_{j≠i}(T−xⱼ). Subtracting two
of these monic polynomials leaves degree at most n−2, hence all Dᵢ
are equal. If all entries were distinct, their product would be a
nonzero square since n is even. But pairing the directed factors
shows that it is (−1)^binom(n,2) times a square. The sign is negative,
and −1 is not a square since Q≡3 mod 4. See
[PackedMoments](FormalResearch/Discrete/PackedMoments.lean)
`product_test`, `slope_equal` and
[PackedParity](FormalResearch/Discrete/PackedParity.lean)
`signed_pairs`, `collision`.

Now there are at most n−1 distinct values. To isolate one, multiply
T−y over the other distinct values. Its degree is at most n−2, so
summing shows the chosen multiplicity is divisible by three. Thus
there are at most ℓ distinct values. A dictionary of ℓ letters and
a map from n positions to its slots give at most Q^ℓ ℓ^n returns,
even counting redundant encodings. See
[PackedDictionary](FormalResearch/Discrete/PackedDictionary.lean)
`triple_count`, `few_letters`, `moment_count`. This yields ρ≤ℓ^n/Q.
At fixed length the numerator is constant, and arbitrarily large
odd k give the claimed bound. The formal proof builds a finite host
for each strict threshold by an explicit exponential comparison in
`moment_threshold`, `moment_witness`, without any limit interchange.

### Recovery and negative controls

Run the earlier commands plus `python3 -B scripts/check_moments.py`.
This separate checker enumerates all distinct six-sets by pairing
ordered halves in fields of orders 3, 9, 27 and 81. Of 296,010
six-sets at order 27 none return; at order 81 there are 1,296 out of
324,540,216. Two negative controls use zero plus all (n−1)st roots
of unity: k=4,n=6 and k=5,n=12. Both give distinct returns through
degree n−2. Dropping either parity restriction in the collision
argument is therefore invalid. This does not preclude a different
construction for those parameters.

The scripts are diagnostic and not trusted. All earlier controls
were rerun. Local build: 2,703 jobs, 504 named checks with only
propext, Classical.choice and Quot.sound, fresh kernel replay, imports
and prohibited-token scan passed. A combined build with the path
draft at 6a287db passed (2,767 jobs, 854 named checks). The field
construction uses the already pinned Mathlib Galois field module;
no version or dependency change is required.

## Packing every pair of leaves: stronger exponent and dense witnesses

This is a new lower construction for the same simple finite hosts as
[Lee, Def. 1.2](https://arxiv.org/pdf/2509.08680#page=2). It strengthens
[the disjoint-arm clock bound and linear-order result](https://github.com/mingulov/formal-research/commit/a74fd9558867bff20454dcd1abf6c7dff0c9a3e1).
For every r ≥ 3 and ℓ ≥ 2, put n=rℓ, κ=1−exp(−2π/√3) and
c=−log(κ)/log(9) ≈ 0.012260725. Then

    (r−2)c ≤ s(C_n^(r)) − n ≤ (r+3) 2^(r−2) − 2r.

The new lower bound is **strictly stronger at every r ≥ 4**, with
twice the preceding leading coefficient in r. At r=3 the same bound
is recovered. [PackedLee](FormalResearch/Discrete/PackedLee.lean)
`Packed.packed_excess`, `Packed.strict_improvement` prove both claims.
There is no matching rank upper bound or assertion of optimality.

At each fixed r and 0 ≤ h < (r−2)c there exist a density floor p₀>0
and constants K,A>0 such that, for **every** ℓ ≥ 2, some simple
r-graph on exactly Kℓ vertices has p≥p₀ and 0<t<p^(n+h), and any
such host on N vertices satisfies ℓ≤A N. See
[PackedDense](FormalResearch/Discrete/PackedDense.lean)
`Packed.dense`, `Packed.matching_order`. This uses ordered edge density
and labelled homomorphisms, not injective maps or fractions of
unordered subsets. The constants can depend on r,h. The converse
uses the shadow estimate below and requires the positive density
floor. No finite attainment at h=(r−2)c is asserted; the endpoint
for the supremum follows because p^s ≤ t at the supremal exponent s.

### One scalar bank

Let a=r−1, D=a(a−1)/2. Label one role as hub and index the other
a roles by leaves. Every leaf i has a phase coordinate and its own
pair-mask table N_i on (leaf i, hub). For each unordered pair i<j
draw a uniform pair-mask table M_ij and a biased triple-trigger
table B_ij on (i,j,hub). In coordinate i require the sum of phases
in an edge to equal

    N_i + ∑_{i<j}(M_ij − B_ij) + ∑_{j<i}(M_ji + B_ji),

reading each entry at the IDs in its stated roles. Thus different
coordinates **share** pair masks and triggers. Two independent scalar
banks use exactly a pairs of ternary phase coordinates per vertex.
See [PackedRoles](FormalResearch/Discrete/PackedRoles.lean) and
[PackedScalar](FormalResearch/Discrete/PackedScalar.lean).

For an arbitrary physical role order, take cyclic block sums before
and after replacing leaf i. Each response coordinate must have zero
change. In the j-coordinate with j≠i only the {i,j} term changes.
Write m_ij for the total change of M_ij on replacing i (its change
at j is −m_ij), and Δ_i B_ij for the change in B_ij. The two
off-diagonal equations give

    m_ij = −Δ_i B_ij,       −m_ij = Δ_j B_ij.

Consequently Δ_i B_ij=Δ_j B_ij. The earlier order-independent
three-role identity forces the sum of its 3ℓ trigger entries to
vanish. After these tests, each diagonal equation fixes one more
independent spoke-mask change. See [PackedOff](FormalResearch/Discrete/PackedOff.lean)
`force_pair` and [PackedReturn](FormalResearch/Discrete/PackedReturn.lean)
`force_all`. This is a necessary-condition argument: no assumption
of sufficiency of the reduced equations is needed.

### Counting the shared restrictions

On the same locally clean layouts as below, each trigger return
has probability ≤κ/3 and each prescribed mask change costs 1/3.
The diagonal targets may depend on all preceding draws. Conditional
on them, the spoke masks are still uniform. Thus one scalar bank
passes with probability at most

    (κ/3)^D 3^(−D) 3^(−a) = κ^D 3^(−a²).

For two banks the factor is κ^(2D) 9^(−a²). The unconditional
phase cap at fixed responses is (9^(r−1−n))^a, leaving

    κ^(2D) 9^(−an) = (κ^(r−2) / 9^n)^a.

See [PackedPrice](FormalResearch/Discrete/PackedPrice.lean)
`price_chain`, `pass_factor`, [PackedSignals](FormalResearch/Discrete/PackedSignals.lean)
`scalar_bound`, `batch_bound`, and
[PackedBatch](FormalResearch/Discrete/PackedBatch.lean) `batch_rate`.

Only whole batches are independently repeated.
[PackedCopies](FormalResearch/Discrete/PackedCopies.lean) `packed_gain`
establishes the clean-layout bound with exponent r−2 whenever q is a
multiple of a. The chart and weighted-repeat argument below now takes
an arbitrary law of q phase rules satisfying `Star.Gain`; independence
between its coordinates is **not** assumed. `Star.gain_witness`
applies that proof unchanged, with `Star.dense_multiple` choosing the
copy count on the required progression. Earlier public theorem
statements are retained as special cases.

### Recovery

Run the earlier commands plus `python3 -B scripts/check_packed.py`.
This independent mod-3 elimination starts from the physical windows,
without the reduced leaf equations. It checks full rank and the
complete residual trigger space for 510 layouts through r=16, including
remote singleton reuse with distinct phase variables. Removing one
pair mask and reversing one trigger sign convention are negative
controls at seven ranks each. The script is diagnostic, not trusted.
The earlier controls pass unchanged. Root build: 2,312 jobs, 463 named
checks with only propext, Classical.choice and Quot.sound, fresh kernel
replay, imports and prohibited-token scan passed. The combined build
with the pointwise path draft at 6a287db passed (2,376 jobs, 813 named
checks). No toolchain or dependency change is required.

## Matching linear witness order at density bounded below

This **strengthens** the [polynomial-size result](https://github.com/mingulov/formal-research/commit/7d0036c26a9bb127ef5af15e00cd5dca5864b903)
below. It is a new finite-order question for the same simple-host
normalization as [Lee, Def. 1.2](https://arxiv.org/pdf/2509.08680#page=2).
As before, d=floor((r−1)/2), κ=1−exp(−2π/√3), c=−log(κ)/log(9).

**Theorem.** Fix r ≥ 3 and 0 ≤ s < d c. There are constants p₀ > 0,
A > 0 and a positive integer K, all chosen **before** the length.
For every ℓ ≥ 2, some ordinary simple r-graph on exactly Kℓ vertices has

    p₀ ≤ p < 1,      0 < t < p^(rℓ+s),

where p is ordered edge density and t is the labelled homomorphism
density of the tight cycle. Conversely **every** such graph on N vertices
has ℓ ≤ A N. The latter holds for **any** prescribed p₀ > 0; the upper
construction only promises *some* p₀ depending on r,s.

* [StarDense](FormalResearch/Discrete/StarDense.lean): `DenseHit`,
  `finite_dense`, `dense_witness` give actual finite witnesses.
* [StarMatching](FormalResearch/Discrete/StarMatching.lean):
  `dense_necessary`, `dense_witness_order`, `dense_excess`.
  The lower bound follows from `violation_size` with
  A=2+(r+1)2^r |log p₀|. No fixed additive correction works even
  with density bounded below and linear order, allowing both constants
  to depend on rank and correction.
* **Scope.** The matching order is in ℓ, not in r or in the constants.
  There is no lower bound independent of r,s on the constructed p₀,
  no practical search algorithm and no assertion of sharp order here
  when p may tend to zero. The endpoint s=d c is not claimed for these
  finite witnesses. No priority claim is intended.

### Why random charts remove the static-color loss

Put n=rℓ, a=r!, α=a^(1−r). A vertex is an ID plus q pairs of
ternary phases. For each unordered (r−1)-set of IDs sample one of
the a injections into the roles independently. Equivalently, append
a blank to the set and sample a permutation. An edge needs r distinct
IDs, consistent role charts on all r deletions, and the previous
shared-hub phase equations for q independent copies.

One injective tuple has a possible orders and each demands r distinct
charts. These events are disjoint, so its chart cost is exactly α.
After the phase price, for P=α/9^q and I available IDs,

    E p ≥ (1−r²/I) P.

See [StarCharts](FormalResearch/Discrete/StarCharts.lean),
[StarMapStep](FormalResearch/Discrete/StarMapStep.lean),
[StarPlacement](FormalResearch/Discrete/StarPlacement.lean) and
[StarSheetMean](FormalResearch/Discrete/StarSheetMean.lean).
A common chart fixes the roles on a shared shadow and the blank
fixes the replaced role. Thus a successful cycle uses just one of
a physical role orders throughout, including across the end.
The phase arrays are independent per *physical position* when
averaging over maps into the full blowup, even when IDs coincide.
[StarRun](FormalResearch/Discrete/StarRun.lean) `required`,
`cycle_mean` give this reduction without an injectivity assumption.

### The weighted cost of repeated local ID pairs

A local arc joins different columns in equal or adjacent blocks.
Let B count arcs whose ordered pair of IDs occurs at least twice.
There are n(r−1) physical shadow slots: delete every position except
the first one in each window. Discard all slots of any block in which
a spoiled arc's first endpoint could appear. At most 2r² B slots
are lost. Each retained shadow contains two IDs uniquely identifying
their positions, and its physical support determines its cut and
omitted column. Hence the remaining chart addresses are all distinct.
The seal probability for one order is at most α^n C^B, with
C=a^(2r²). See [StarSlots](FormalResearch/Discrete/StarSlots.lean),
[StarTickets](FormalResearch/Discrete/StarTickets.lean) and
[StarSealed](FormalResearch/Discrete/StarSealed.lean). This includes
ℓ=2.

On B=0, *singleton IDs may still repeat*. Any two distinct roles
observed at one cut identify their positions. Consequently all
selected trigger keys on each arm remain distinct, and one table
entry still forces each mask difference onto the ternary field.
[StarNear](FormalResearch/Discrete/StarNear.lean) and
[StarNearProb](FormalResearch/Discrete/StarNearProb.lean) give the
original averaged phase cost κ^(dq)/9^(nq). On B>0 retain the
unconditional phase cap 9^((r−1)q)/9^(nq) before discarding every
return equation. This avoids any dependence on the least probability
of the biased signal.

For I ≥ Mℓ, M ≥ 1, put D=6r and
U=rD(2D+rD)/M. This bounds the sum of all two-arc repeat probabilities:
overlapping arcs cost at most 1/I, disjoint arcs 1/I². A maximal
packing of k repeats on disjoint positions touches at most 4Dk arcs.
Untouched spoiled arcs have distinct labels among themselves, each
also seen on a touched arc; hence B ≤ 8Dk. Independence on disjoint
supports and a geometric sum give, when C^(8D)U ≤ 1/2,

    E[C^B ; B>0] ≤ 2 C^(8D) U.

See [StarSwap](FormalResearch/Discrete/StarSwap.lean) through
[StarLinearIDs](FormalResearch/Discrete/StarLinearIDs.lean)
`linear_tail`. For each fixed q choose M ≥ 2r³ large enough that
this expectation is ≤ κ^(dq)/9^((r−1)q). Combining the two cases
and summing over orders gives, under the **same law** as for p,

    E t ≤ 2 a κ^(dq) P^n.

See [StarChartRate](FormalResearch/Discrete/StarChartRate.lean),
[StarFixed](FormalResearch/Discrete/StarFixed.lean) and
[StarSheetLaw](FormalResearch/Discrete/StarSheetLaw.lean).

### Selecting a single dense host

Choose q first so 2a κ^(dq) < (P/4)^s / 4; this is possible exactly
in the required strict range since κ^d 9^s < 1. Then choose M as
above, I=Mℓ. Bernoulli gives (1−r²/I)^n ≥ 1/2. If every graph with
p ≥ P/4 failed the strict inequality, pointwise

    t ≥ (P/4)^s [p^n − (P/4)^n].

Integer Jensen gives E[p^n] ≥ (E p)^n ≥ P^n/2, contradicting
the upper bound on E t. Thus p₀=P/4 and K=M·9^q work.
[StarSelect](FormalResearch/Discrete/StarSelect.lean) and
[StarConst](FormalResearch/Discrete/StarConst.lean) verify the
selection and all parameter choices. Positivity of t follows from
the finite shadow bound.

### Recovery

Run the earlier commands plus `python3 -B scripts/check_dense.py`.
The independent control enumerates 25,490 equality relations on
physical positions for (r,ℓ)=(3,2),(3,3),(4,2), checks the retained
shadows, the maximal packing bound and the weighted tail with exact
integer arithmetic. All 46,656 role atlases on four IDs at r=3, q=0
give 33,696 and 38,880 total labelled closed walks at n=6 and 9,
matching the global chart count. At n=9, 288 of 528 locally injective
words have incompatible role demands. Another 756 layout tests include
larger ranks; remote singleton reuse is tested separately from repeated
pairs. These controls check counting, not a numerical excess witness.
Local build: 2,302 jobs, 420 named checks with only propext,
Classical.choice and Quot.sound; fresh kernel replay, imports and
prohibited-token scan passed. The combined build with the path draft
at 9a59a95 passed (2,358 jobs, 747 named checks).

## Polynomial-size simple hosts realize the linear-rank obstruction

This complements the [necessary size bounds](https://github.com/mingulov/formal-research/commit/2d208c384d51480a9b6ce12fc22015faee76f29b).
Use d=floor((r−1)/2), κ=1−exp(−2π/√3) and c=−log(κ)/log(9)
as in the shared-hub theorem below. For **every** fixed r ≥ 3 and
every 0 ≤ s < d c, there exists a natural B=B(r,s) such that at
**every** ℓ ≥ 2 some ordinary simple r-graph on N ≤ ℓ^B vertices has

    0 < p < 1,      0 < t < p^(rℓ+s),

where p is ordered edge density and t is the labelled homomorphism
density of the tight cycle. This is `Star.polynomial_witness` in
[StarOrder](FormalResearch/Discrete/StarOrder.lean), not a claim about
a supremum being attained. In particular no fixed additive correction
works even if witnesses are restricted to polynomial order in the
length, allowing the polynomial exponent to depend on rank and
correction (`polynomial_excess`). The gap between necessary and
sufficient host orders is open here; **B is not uniform in r or s**.
This construction gives existence, not an efficient search algorithm
or an assertion that the orders obtained are practical.

### Two obstacles to a polynomial order

The earlier proof lets an ID alphabet tend to infinity at each
copy count and then lets the copy count tend to infinity. A fixed
rainbow-role penalty in p is raised to the full length rℓ, and
charging every collision by one ignores a small phase factor. Either
cost can suggest an exponential order. Both must be treated.

1. **Static colors, not prescribed parts.** Let Q=2r³ℓ. Use colors
   in Z/Q; an edge needs r distinct colors with sum zero. Conditional
   on zero sum, each pair has collision probability exactly 1/Q:
   a third coordinate absorbs the sum while the chosen two control
   their difference. See [StarColors](FormalResearch/Discrete/StarColors.lean)
   `total_collision`, `color_rate`. For each *unordered* valid color
   set, fix any bijection to the r roles. Reuse the same table rule
   as before on the resulting roles. The graph is simple, the rule
   does not use a physical order, and any ordered valid color tuple
   allows free choice of IDs and all but one phase pair per copy.
   Thus for q copies,

       p ≥ (1−r²/Q) / (Q·9^q).

   See [StarShade](FormalResearch/Discrete/StarShade.lean) `shade_iff`
   and [StarDyedEdge](FormalResearch/Discrete/StarDyedEdge.lean)
   `shade_density`. Consecutive windows differ by replacing a single
   color. The sum constraint forces that color to be unchanged, so a
   successful cycle repeats one fixed color tuple, and hence one
   fixed role layout. [StarFrozen](FormalResearch/Discrete/StarFrozen.lean)
   and [StarToned](FormalResearch/Discrete/StarToned.lean) charge at
   most Q^r layouts instead of Q^(rℓ).
2. **Count phases before discarding repeated IDs.** Even on arbitrarily
   colliding IDs there are at most 9^((r−1)q) successful phase arrays
   at fixed roles, IDs and tables. This is the deterministic phase
   argument, independent of any independence of trigger values.
   On collision-free IDs the stronger averaged bound from the shared
   hub applies. With I IDs assume

       rℓ² 9^((r−1)q) ≤ I κ^(dq).

   The collision term then costs no more than the clean term.
   [StarGuard](FormalResearch/Discrete/StarGuard.lean) `guarded_layout`
   and [StarMeasured](FormalResearch/Discrete/StarMeasured.lean)
   `finite_shade` give a deterministic graph on Q·I·9^q vertices with

       t ≤ 2 Q^r κ^(dq) / (Q·9^q)^(rℓ).

   Both density bounds hold on this **same** finite graph.

### Choosing parameters

Set β=1/(κ^d 9^s)>1. Choose q with

    4 Q^r (2Q)^s < β^q ≤ β Q^L,

where L is any fixed integer large enough for the left threshold to
be ≤ Q^L. Choose I = rℓ² K^q for an integer K ≥ 9^(r−1)/κ^d.
Bernoulli's inequality yields (1−r²/Q)^(rℓ) ≥ 1/2. Cancelling the
common factor (Q·9^q)^(−rℓ) now gives the desired strict inequality.
Since (9K)^q ≤ (β^q)^A for a fixed integer A, the order is bounded
by a polynomial, with all constants absorbed into ℓ^B because ℓ ≥ 2.
See [StarScale](FormalResearch/Discrete/StarScale.lean) `covered`,
`clock_margin`, `color_margin` and [StarPlan](FormalResearch/Discrete/StarPlan.lean)
`plan`. These choices use no unproved estimates on logarithms or
unknown asymptotic thresholds.

### Recovery

Use the shared-hub commands below and
`python3 -B scripts/check_color_order.py`. The control enumerates
32 zero-sum geometry cases and four actual small simple graphs with a
fixed table response. One-step physical walks match the direct phase
tests at 972, 2430, 62208 and 369360 labelled closed walks. These toy
graphs test the counting argument, not the strict violation. There
are 90 separate decimal parameter diagnostics through r=32, ℓ=10^12;
no script is a premise. Local build (2,276 jobs), 328 named checks
(only propext, Classical.choice and Quot.sound), fresh replay, imports
and prohibited-token scan passed. The combined build with the path
draft at 9a59a95 passed (2,332 jobs, 655 named checks).

## Every fixed simple host eventually beats the edge-power bound

A finite-size refinement of the [two-sided inequality](https://github.com/mingulov/formal-research/commit/c8145792b5508c7367cdfc628de02936334cdc87).
The positive excess takes a **supremum over hosts at each length**.
The order of quantifiers matters. For r ≥ 3 let G be any simple
r-graph on N vertices, p its positive ordered edge density, ℓ=m+2,
t the labelled density of the tight cycle of length rℓ. Write
B=(r+1)2^r−4r. In the namespace `FormalResearch.Discrete.Tight`:

* [ShadowBound](FormalResearch/Discrete/ShadowBound.lean)
  `fixed_host_gain` proves t / p^(rℓ) → ∞ for each fixed G.
  `violation_size` shows that *any* violation t < p^(rℓ) requires

      m < (r+1) N log N,        m r < B N log(1/p).

  In particular the necessary size is linear in length at fixed r
  and density bounded below. Without that density restriction the
  first inequality still forces N log N to grow at least linearly.
* More precisely, `shadow_bounds` gives

      log(t/p^(rℓ)) ≥ m r / N
        − min{ r(r+1) log N + (3r−1) log p, B log(1/p) }.

  These are natural logarithms. Neither the order of the smallest
  possible witnesses nor an optimal coefficient is claimed.

**Proof.** Project a uniformly sampled ordered edge away from one
position. Its entropy deficit relative to r−1 independent uniform
letters is the surplus in the expected log fiber size, over log(Np).
Two of the remaining positions cannot coincide. Under the uniform
reference law they coincide with probability 1/N. The finite entropy
inequality against the uniform mass cut down to the allowed set gives
a deficit ≥1/N (`entropy_miss`, `shadow_loss` in
[ShadowEntropy](FormalResearch/Discrete/ShadowEntropy.lean)).
The diagonal opening already suffices: store just one edge twice,
apply the scan estimate with the improved rate and pay at most r
times the opening entropy deficit. Alternatively open with the full
cube and use the same improved rate. [ShadowScan](FormalResearch/Discrete/ShadowScan.lean)
`shadow_cost` and `diagonal_cost` give both arguments. No rate of
convergence for a Markov chain is assumed. The argument uses r ≥ 3
and simplicity; it is not asserted for all ordered relations.

**Checks.** Rerun the root build, named audit, imports and fresh replay
as below, plus `python3 -B scripts/check_shadow.py`. The latter
enumerates all 44 nonempty simple hosts up to isomorphism of rank
3 or 4 on at most five vertices. It counts walks on ordered
(r−1)-windows, independently of the sweep model. Both bounds passed
on 308 host/length pairs through ℓ=97, even replacing exp(1/N) by the
stronger N/(N−1) per step in this diagnostic. Only the displayed
bounds above are claimed here. Local build (2,266 jobs), 297 named
three-axiom checks, imports, prohibited-token scan and fresh replay
passed. The combined build with the path draft at 9a59a95 also passed
(2,322 jobs, 624 named checks).

## New lower bound: the excess grows at least linearly in r

This strengthens the [single-clock result](https://github.com/mingulov/formal-research/commit/52f203ec64dd97a20a77a6d52a49e4c5b320c4f3)
on this branch. For the supremum s in [Lee, Def. 1.2](https://arxiv.org/pdf/2509.08680#page=2),
which **includes** the edge count, write

    c = −ln(1−exp(−2π/√3)) / ln 9 ≈ 0.012260725,
    d = floor((r−1)/2).

For every r ≥ 3 and ℓ ≥ 2, the kernel checks

    d c ≤ s(C_{rℓ}^(r)) − rℓ ≤ (r+3) 2^(r−2) − 2r.

The upper bound is unchanged. The new lower bound rules out **any**
additive bound independent of r. At each fixed r it remains an
order result in ℓ; the optimal growth in r and best constants are
not determined. This is separate from the previous applications to
[Lee §6, Conjectures 6.1 and 6.2](https://arxiv.org/pdf/2509.08680#page=19).
No claim of priority.

Declarations in `FormalResearch.Discrete.Tight.Star`:

* [StarLee](FormalResearch/Discrete/StarLee.lean) `excess_at_length`
  states both inequalities with literal ℓ. `finite_witness` produces
  an actual finite positive-density simple host for every smaller
  nonnegative correction. `no_uniform_correction` chooses a threshold
  R depending only on the proposed correction; for **all** r ≥ R and
  **all** ℓ ≥ 2 there is such a counterexample. The host may depend
  on r and ℓ. `excess_diverges` allows any sequence of lengths as
  r → ∞; there length is parameterized by ℓ−2.
* [StarLower](FormalResearch/Discrete/StarLower.lean) `sidorenko_lower`
  removes the two finite sampling costs in order: first the ID-collision
  term at fixed q, then the role penalty by repetition q → ∞.
  No infinite model or compactness assumption enters the definition of s.

### Why the clocks do not pay for extra coordinates

Choose one hub role, d pairs of leaf roles and e=(r−1) mod 2 spare
roles. A vertex carries a role, an ID and **one** pair of ternary
phases per copy, regardless of d. An edge must be rainbow. For each
leaf pair use the two leaves as roles 0,1 of a triangle and the
common hub as role 2. Independently sample a trigger table B indexed
by those three IDs and uniform pair tables U01,U02,U12. To prescribe
the total phase pair, add contributions from all triangles:

    X = Σᵢ (U02ᵢ + U12ᵢ + Bᵢ) + Σⱼ Aⱼ,
    Y = Σᵢ (U01ᵢ + U12ᵢ − Bᵢ) + Σⱼ A′ⱼ.

Spare terms are uniform masks indexed by the spare and hub IDs.
All tables are independent except for the explicit shared appearances.
Crucially these are **two equations, not 2d**. Every fixed table
choice has edge density at least 1/(rʳ·9ᵠ), as before.

Fix a successful role order and IDs distinct within each role.

1. For any cut, sum the ℓ equations at that offset. Both phase sums
   are independent of the cut. Advancing across a leaf changes just
   one triangle, so the two leaf differences of each triangle vanish
   separately. [StarLocal](FormalResearch/Discrete/StarLocal.lean)
   `leaf_forces` shows these two tests already fix its three mask
   differences and require the sum of its 3ℓ triggers to vanish.
   The hub does **not** need to isolate an individual triangle.
   [StarWiring](FormalResearch/Discrete/StarWiring.lean) and
   [StarForcing](FormalResearch/Discrete/StarForcing.lean) `forced`
   combine these conditions for every interleaving and orientation.
2. [StarUniform](FormalResearch/Discrete/StarUniform.lean)
   `mask_uniform` proves joint uniformity on 3d+2e ternary slots.
   [StarProbability](FormalResearch/Discrete/StarProbability.lean)
   `returns_bound` uses independent trigger tables even when hub
   indices coincide. For n=rℓ the per-copy chance is at most

       9^(r−1−n) · 3^(−3d−2e) · Pr[return]^d
         = 9^(−n) · (3 Pr[return])^d
         ≤ 9^(−n) · (1−exp(−2π/√3))^d.

   The identity uses r−1=2d+e. The 9^(r−1) phase cap is
   applied **once**. We use only necessity of the local tests.
3. [StarCopies](FormalResearch/Discrete/StarCopies.lean) and
   [StarAverage](FormalResearch/Discrete/StarAverage.lean)
   repeat after fixing roles/IDs, then average over all vertex maps.
   The small `Readout` interface in [ClockPhases](FormalResearch/Discrete/ClockPhases.lean)
   makes the original phase, edge and assignment arguments work
   for a general fixed response to the IDs, preserving the original
   single-clock theorems as well.

### Recovery

Reuse the pinned dependencies and cache imports in the single-clock
section below. From the project root:

    lake build
    lake env lean FormalResearch/Audit.lean
    python3 scripts/check_imports.py
    lake env leanchecker --fresh FormalResearch
    python3 -B scripts/check_star.py
    python3 -B scripts/check_clock.py
    python3 -B scripts/check_tight_cycles.py

Local verification: 2,263 jobs and 288 named checks (propext,
Classical.choice, Quot.sound only), import and prohibited-token
checks and full fresh replay passed. [check_star.py](scripts/check_star.py)
independently eliminates the raw phase and mask columns over Z/3.
In all 2,730 layouts the rank was 2n−d and the residual row space
was exactly the span of the d separate trigger-sum rows. Includes
every order for r=3…6 at ℓ=2,3,5 and 120 seeded larger layouts through
r=52. Removing a shared mask from any one of three triangles in the
8-role control creates a fourth constraint. The earlier 2,650
single-clock and 2,016 uniform plus 2,016 product-law upper checks
also passed. No script output is a proof premise.

## Tight-cycle upper bound (15 Dec 2026)

Source: private [BRIDGE](https://github.com/mingulov/impwaf/blob/edb0e6a841f589fc3eaed3db2efa7aa3c03258d4/research/2026-12-14-trust-saffron/BRIDGE.md)
for the model, and the scan estimate of
[SCANS §3](https://github.com/mingulov/impwaf/blob/edb0e6a841f589fc3eaed3db2efa7aa3c03258d4/research/2026-12-14-trust-saffron/SCANS.md).
The [independent review](https://github.com/mingulov/impwaf/pull/23)
was read at `535b3d9049772820a7249faad96e90f387b339dc`.
All declarations below are in `FormalResearch.Discrete.Tight`.

**Main theorem.** `tight_uniform` in `TightUniform.lean`. Let G be any
simple r-uniform hypergraph on a finite nonempty host of size n,
r ≥ 2. Put ℓ = m + 2 for arbitrary natural m. Then

    (r! |G| / n^r) ^ (rℓ + (r+3)2^(r−2) − 2r) ≤ hom(C_{rℓ}^{(r)},G) / n^(rℓ).

The Lean exponent is written as r*m + (r+3)2^(r−2). `triple_cycle`
specializes it to **3ℓ + 6**. For uniformity four it is 4ℓ + 20.
This improves the constants of both private drafts (for triples, 44
in BRIDGE and 20 in SCANS). It is a
uniform additive-constant **upper bound on the exponent** in the
normalization of [Lee, §6, Conjectures 6.1 and 6.2](https://arxiv.org/pdf/2509.08680#page=19).
The original checkpoint was a direct finite inequality. The continuation
below also formalizes the extremal exponent and its matching lower order. No claim to priority.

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
  residue-class order, not in rotated order.
* `tight_product` in `TightWeighted.lean` proves the same statement for
  arbitrary finite product laws on the labels, including zero weights.
  `edgeProb` and `cycleProb` use independent samples, one per physical
  position, with a different law allowed for each residue. `block_map`
  and `weighted_image` lift the relation to independent uniform samples;
  `Law.draw_limit` proves convergence from common-denominator rounding.
  This finite extension requires no asymptotic approximation in the
  theorem statement.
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
   handles m = 0. `indexed_bound` is the original scan-only estimate,
   with excess (r+1)2^r − 4r, retained for comparison.

**Improvement: remove two unnecessary coordinates from the entropy
charge.** Let i be the first coordinate, j the last. Start from an
interior cube on the r−2 other coordinates. Duplicate j and then i to
obtain the full opening pair. The continuation is treated differently:

1. In a link back to the hub, every proper mixed tuple ignores both
   current i and hub j. The two endpoint tests hold automatically.
   `reclose` and `transfer_hub` formalize this. The first transfer
   sums over current i, so its value is also independent of the old
   current i. Hence `splice`: in the continuation's expected log
   weight **only**, remove both duplications exactly. The opening
   entropy itself is still computed on the full cube.
2. Now refresh hub j for free and take the first current i update
   genuinely. In the interior cube the endpoints agree at i and j.
   Deleting hub j is lossless because current j is retained; even
   after the hub refresh, deleting current i is lossless since hub i
   is retained. `hub_gain` and `current_gain` each earn at least
   log n − D of entropy. The refreshed law still supports closure,
   by `refresh_close`; its entropy deficit under the 2 log |R| cap
   is at most 2^(r−2)D.
3. For m ≥ 1 the remaining word has one boundary letter missing.
   `continuation` applies `Stable.peel` with quota r−1, not r.
   `spliced_cost` also handles m = 0 without taking a nonexistent
   first step. `reduced_log` charges 2^r D for the opening,
   mrD for the interior baseline, and at most (r−1)2^(r−2)D in
   excess interior cost. `reduced_bound` eliminates logarithms;
   `tight_cycle` then handles R empty. There is no assumption of
   independence between windows or claim of sharpness.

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

Local build: 1,971 jobs, 134 named checks including the prior result
(only propext, Classical.choice and Quot.sound). All modules imported;
the prohibited-token scan on 22 Lean files passed. Fresh kernel replay exited 0.

The independent integer control checked 2,016 uniform and 2,016 weighted
inequalities for binary labels and ℓ = 2…7 (all r = 2,3 relations and 64 seeded r = 4 relations).
It also compared 672 pairs of counts with direct enumeration on cyclic
labels; 1,788 of 2,016 counts differ from the independent-block count.
The controls are not premises. Recover starting at `tight_uniform`,
then `tight_cycle`, `reduced_bound`, `reduced_log` and `splice`.
The [earlier scan-only checkpoint](https://github.com/mingulov/formal-research/commit/81f7f4e45e5d33162fa53682a727fa0b5e9bb4c2)
passed 96 named checks, fresh local replay and [CI validation of 275 declarations](https://github.com/mingulov/formal-research/actions/runs/49440022485).
The starter proof has a narrower import but an unchanged statement
and proof.

## Positive excess uniform in the uniformity (15 Dec 2026)

Source: [FLUX §§1–3](https://github.com/mingulov/impwaf/blob/edb0e6a841f589fc3eaed3db2efa7aa3c03258d4/research/2026-12-14-trust-saffron/FLUX.md)
at `edb0e6a841f589fc3eaed3db2efa7aa3c03258d4`. We keep the three
special roles, a shared triple trigger and the ternary clock, but
**replace** the facet colours by two vertex phases and pair masks.
This proves the claimed order by a different finite construction, not a
line-by-line verification of the facet colouring or a concentration lemma.

**Main result.** In `FormalResearch.Discrete.Tight`, `tight_excess`
in `ClockLower.lean` proves, simultaneously for r ≥ 3 and ℓ ≥ 2,

    0 < −log(1−exp(−2π/√3)) / log 9
      ≤ s(C_{rℓ}^(r)) − rℓ ≤ (r+3)2^(r−2) − 2r.

The lower constant (about 0.012260725) works for **all** r. FLUX had
(r−1) log 3 in the denominator, equal to log 9 only for triples. The
upper bound is still uniform only in ℓ for fixed r. The conclusion is
a matching order in ℓ, not a best constant, convergence of the excess,
or a claim about priority.

* `TightExponent.lean`: `edgeD`, `cycleD`, `spectrum` and `sidorenko`
  implement [Lee v2, Def. 1.2](https://arxiv.org/pdf/2509.08680#page=2):
  the supremum of nonnegative real s attained by some nonempty finite
  host with positive cycle density equal to the s-th power of the edge
  density. This s includes the edge count. `sidorenko_forall` derives
  the host inequality without presupposing attainment of the supremum.
* `TightLee.lean`: `excess_at_length` takes ℓ literally (the underlying
  functions use m = ℓ−2). `finite_witness` produces an actual finite
  positive-density host violating the power inequality at **every**
  smaller nonnegative correction, with a possibly different host for
  each correction. `tight_leading` proves s/ℓ → r for each fixed r ≥ 3.
  `lee_61` specializes to r = 3 and `lee_62` exhibits a multiplicative
  constant chosen before ℓ for r ≥ 4, precisely the two targets on
  [p. 19](https://arxiv.org/pdf/2509.08680#page=19).

### Lower proof, in audit order

1. A vertex consists of a role in {0,1,2} ⊔ [k] (k = r−3), an ID
   in a finite group J, and a pair of ternary phases for each of q
   copies. All roles must occur once per edge. Each copy prescribes
   the sum of the r phase pairs by two equations in Z/3:

       X = U02 + U12 + B + Σ Aₑ,
       Y = U01 + U12 − B + Σ A′ₑ.

   Uij is indexed by the two IDs in roles i,j, Aₑ and A′ₑ by the
   IDs in extra role e and role 0, and B by the three core IDs. All
   these random tables are independent; U12 and B are each shared
   across the two equations. The host for any fixed tables is an
   ordinary simple r-graph (`graph_uniform`). For **every** table,
   one role ordering and completion of the last phase pair give
   `edge_density` ≥ 1/(r^r 9^q). Discarding other orders is harmless
   after q → ∞. No edge density concentration is needed.
2. `fixed_roles` forces every successful cycle to repeat one permutation.
   `Consistent.total` sums window equations over ℓ blocks at a fixed
   offset. Those phase sums do not change when moving one role across
   the cut. For a pair table the changes at its two roles are opposite
   (`pair_opposite`). If IDs are distinct **within each role**, its
   change is uniform: `pairDiff_onto` inserts a single nonzero cell,
   and `mask_uniform` proves joint uniformity of 2k+3 changes.
3. `forced` fixes all 2k+3 changes and equates two core trigger changes.
   In either cyclic orientation that equality forces the sum of the
   3ℓ trigger entries to vanish in Z/3 (`sum_triggers`).
   `trigger_distinct` establishes their independence from distinct
   table indices, including ℓ = 2. `phase_det` gives **at most**
   9^(r−1) assignments once an initial block minus one phase pair
   is specified as free data. Only necessity is used, not a converse
   solvability claim. Thus, writing n = rℓ, one copy succeeds with
   probability at most

       9^(r−1−n) 3^(−2k−3) Pr[Σ B = 0] = 9^(−n) · 3 Pr[Σ B = 0].

4. `clock_formula` uses the nontrivial cube root of unity to compute
   3 Pr[Σ B = 0] exactly. `clock_length` chooses a Bernoulli trigger
   whose complex moment has argument 2π/(3·3ℓ). Its (3ℓ)-th power has
   negative real part, and cos x + √3 sin x ≤ exp(√3 x) yields the
   uniform cap `clockFactor` = 1−exp(−2π/√3). `one_copy` and
   `repeat_bound` raise the resulting bound to q **conditional on the
   same roles and IDs**, never multiplying the role cost by q.
5. The bijection in `labeled_rate` averages over all vertex maps,
   including repeated vertices. `collision_bound` charges bad IDs
   by at most rℓ²/|J|. `clock_average` and `finite_clock` combine this
   with the unconditional edge bound. `repeated_clock` takes |J| → ∞
   at fixed q first. `sidorenko_lower` then takes arbitrarily large q
   to discard the constant r^r. These are bounds on a supremum over
   finite hosts, not an infinite random host premise.

### Recovery and cross-checks

Resume from `tight_excess`, `finite_clock`, `clock_average`, `one_copy`,
`forced`, and `sum_triggers`; the Lean files are directly imported.
Use the earlier cache line plus:

```sh
lake exe cache get Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds Mathlib.Data.ZMod.Basic Mathlib.Tactic.Abel Mathlib.Tactic.FinCases
lake build
lake env lean FormalResearch/Audit.lean
lake env leanchecker --fresh FormalResearch
python3 scripts/check_imports.py
python3 scripts/check_tight_cycles.py
python3 scripts/check_clock.py
```

The independent Python control builds raw equations on physical
windows, eliminates all phase and mask variables over Z/3 and checks
for rank 2n−1 with a single residual equation containing all 3ℓ triggers
with the same sign. All 2,650 tests passed: all role permutations for
r = 3…6 at ℓ = 2, 3, 5 plus 40 seeded larger instances through r = 26.
Deleting the shared 12 mask leaves two constraints already for r = 3,
ℓ = 2. At θ = 1/4 the six-trigger return factor is 3810/4096,
**before** role cost. The checks are not Lean premises.

Local Lean 4.33.0 / pinned Mathlib: the combined build passed (2,253
jobs), 243 named checks used only propext, Classical.choice and
Quot.sound. Fresh kernel replay of the combined root, the direct-import
check and the prohibited-token scan all passed. The earlier upper controls
were rerun unchanged (2,016 uniform and 2,016 weighted inequalities).

## Partite paths, an entropy sampler and Lee’s Problem 6.3

**Status: theorem checked.** Separate direction stacked on [#8,
52f203e](https://github.com/mingulov/formal-research/commit/52f203ec64dd97a20a77a6d52a49e4c5b320c4f3)
for its finite-law and host definitions. Original private claim:
[impwaf #17, PATHS.md](https://github.com/mingulov/impwaf/blob/edb0e6a841f589fc3eaed3db2efa7aa3c03258d4/research/2026-12-14-trust-saffron/PATHS.md),
commit `edb0e6a841f589fc3eaed3db2efa7aa3c03258d4`. Namespace
`FormalResearch.Discrete.Paths`. The proof here is different from the
notebook: a log-test estimate replaces pointwise pruning, the loss
constant and the tensor-power limit. It does **not** claim the
notebook’s stronger pointwise marginal-density control.

### Statement and scope

Rechecked [Lee, arXiv:2509.08680v2, Definition 1.2, p. 2](https://arxiv.org/pdf/2509.08680#page=2)
and [Problem 6.3, p. 19](https://arxiv.org/pdf/2509.08680#page=19).
The definition is for r-partite r-graphs. The problem omits the word
“partite”. We retain that domain explicitly. No priority claim.

* [`lee_63`](FormalResearch/Discrete/PathLee.lean) gives exactly the
  existential upper bound with the explicit function
  **fᵣ(Δ) = 1 + ∑_{j=0}^{r−2}(1+Δ)^j**. It applies for all r ≥ 2, all
  natural Δ and every finite simple r-partite F of maximum degree ≤ Δ.
  The exponent is the supremum of nonnegative s such that some finite
  nonempty simple r-uniform host G gives t(F,G) = t(edge,G)^s > 0.
  It includes the edge count. `exponent_forall` checks that this
  supremum controls every positive-density host without assuming a
  maximum is attained.
* `exponent_le` proves the finer bound s(F) ≤ B for each part order.
  `exponent_linear` only requires degree ≤ Δ in the middle parts.
  The path weights start at 1 on active first-part vertices. Each
  subsequent weight is the sum of the weights of **distinct** earlier
  co-neighbors. Isolates cost 0. Thus B, their sum, counts directed
  shadow paths from the first part, including trivial ones.
* [`Partite`, `hom_bound`, `hom_linear`](FormalResearch/Discrete/PathHost.lean):
  a part coloring is bijective on every edge; `partite_uniform`
  derives uniformity. Maps of vertices need not be injective. The
  density denominator is |V(G)|^|V(F)|; the single-edge density is
  r!·|E(G)|/|V(G)|^r, as verified via `ordered_density`.
* [`path_bound`](FormalResearch/Discrete/PathSampler.lean) holds in
  the broader setting of any finite r-ary relation of product density
  p, r ≥ 1. Using the same relation for each edge and independent
  labels with one law per part, the probability of satisfying all
  edges is at least p^B. Empty relations, zero masses, isolated slots
  and repeated edge indices are allowed. The common finite label and
  slot types allow different parts to be padded with zero masses and
  isolated slots. `slots_fits` and `diagonal_mass` verify the literal
  projection from rectangular assignments to ordinary vertex maps.

### Proof map: a single sampler, all observed subsets

Use natural logarithms. For every p > 0, [`sampler`](FormalResearch/Discrete/PathSampler.lean)
constructs a law ν supported on solutions. For every subset S of
coordinates and test f depending only on S, nonnegative everywhere
and positive on that support,

    Eν log f ≤ log Eπ f − w(S) log p,    Eπ f > 0.

Here π is the independent product law, w(S) sums the path weights.
This variational entropy statement gives the probability bound by
testing the indicator of solutions. It does not divide by zero:
all support and positivity conditions are proved at the point of use.

1. [`PathPattern`](FormalResearch/Discrete/PathPattern.lean) stores
   the **latest** part at coordinate 0 for deletion by `Fin.succ`.
   Earlier weights are unchanged. `charge` uses max(1,w(Nᵥ)) on
   active vertices; this uniformly covers the first part. In later
   parts Nᵥ contains an active first-part vertex.
2. Let q(z) be the link density at a candidate last label z. Draw
   z from π₀ tilted by q(z)/p, then draw the earlier assignment Y
   from the inductively obtained sampler of that link.
   [`tilt_test`, `tilt_cost`](FormalResearch/Discrete/PathEntropy.lean)
   prove that the anchor costs K = E log q(z) − log p ≥ 0.
   The expected earlier charge for weight w is w(−log p − K).
   An earlier-only test costs no K; a joint test observing z costs
   one K, still within −w log p whenever w ≥ 1.
   [`anchor_joint` and `anchor_earlier`](FormalResearch/Discrete/PathAnchor.lean)
   are the two versions of this cancellation.
3. For each new vertex v, let aᵥ(Y) be the original mass of labels
   satisfying all its incident edges. The anchor is one such label.
   Test the joint law with the indicator of this condition divided
   by aᵥ(Y). It depends only on z and Nᵥ, and its independent mean
   is at most 1, even with zero extension masses off the support.
   [`prepare`](FormalResearch/Discrete/PathPrepare.lean) obtains
   E[−log aᵥ(Y)] ≤ −w(v) log p for all v under **one** earlier law.
   For an isolate aᵥ = 1.
4. Discard z and independently redraw each new label restricted to
   its valid extensions given Y. [`block_marginal`, `row_budget`](FormalResearch/Discrete/PathRows.lean)
   show that a test observing only T of the new labels pays exactly
   the indicated sum of upper bounds over T. Average over Y and use
   the earlier estimate on the test integrated against the original
   unrestricted row. `redraw` combines these costs without conditioning
   on a simultaneous high-density event.
5. [`PathDegree`](FormalResearch/Discrete/PathDegree.lean) avoids
   counting individual paths. Sum old weights along one edge to obtain
   its load. A new vertex costs at most the sum of old loads over
   incident edges; sharing a neighbor only helps. Thus the maximum
   load starts at 1 and grows by at most 1+Δ at each middle part.
   Summing anew over incidences gives `count_le`, i.e. B ≤ fᵣ(Δ)e(F).

### Reproduction and negative control

Use the pinned Lean and Mathlib caches above, then:

```sh
lake build
lake env lean FormalResearch/Audit.lean
lake env leanchecker --fresh FormalResearch
python3 scripts/check_imports.py
python3 scripts/check_paths_entropy.py
```

Local: 2,262 build jobs. 311 named checks used only propext,
Classical.choice and Quot.sound. Import and prohibited-token checks
passed. Fresh kernel replay passed.

The separate Python control enumerates actual satisfying probabilities
and every KL marginal on small positive-density instances, not
pointwise density ratios. 950 instances overall; 75,336 marginals
checked. A negative control catches the necessity of the change of
measure: one equality edge, earlier law (0.999,0.001), uniform last
law. With an **untilted** anchor the earlier marginal costs about
2.761 nats, strictly exceeding its log 2 budget. These floating-point
tests are independent diagnostics, not premises.

### The domain is exact, even using strictly positive densities

Independent extension of the caveat in PATHS, following the [partite
checkpoint](https://github.com/mingulov/formal-research/commit/011e2f5827fc853ef0e85e4052342fb93f297c78).
[`bounded_iff_partite`](FormalResearch/Discrete/PathObstruction.lean)
proves, for every r ≥ 2 and finite simple r-uniform F:

    the set of attainable real exponents in Definition 1.2
    is bounded above  ⇔  F admits an r-partite coloring.

It would not suffice to exhibit a host with **zero** homomorphism
density, because the definition explicitly excludes that case. The
proof concerns boundedness of the spectrum, not the numerical value
of Lean’s real `sSup` on an unbounded set.

* Take a complete balanced r-partite host on triples (color, tag,
  layer), with tags indexed by the pattern vertices plus one dummy,
  and layers 0,…,n. Add all r-edges inside layer 0. This host is
  simple and r-uniform. The edge density is at least r⁻ʳ, counting
  just the natural color order (`obstruction_edge`).
* Mapping every pattern vertex into color 0, its own tag and layer 0
  is injective and valid, hence the homomorphism density is positive.
  If F is not r-partite, every homomorphism hits layer 0, since
  otherwise the projected colors give a valid coloring (`must_hit`).
* A union bound over all pattern vertices gives density ≤ |V(F)|/(n+1).
  For every natural k, choose n to make this less than (r⁻ʳ)^k.
  `obstruction_gap` gives the finite witness; `unbounded_nonpartite`
  then gives a positive-density exponent larger than any real bound.

The earlier pinned commands passed with 2,263 jobs and 323 named
checks, only propext, Classical.choice and Quot.sound. Fresh replay,
direct imports and prohibited-token scan passed. Additional control:
`python3 scripts/check_paths_obstruction.py` enumerates unordered
edges and triangles for F = K₃, n = 0,1,3,7,15,31. The largest host
has 256 vertices; its edge and triangle densities are respectively
4099/8192 and 579/1048576. This is a diagnostic only.

## Pointwise path budgets: sharp losses and connected obstructions

**Question.** How much stronger would a pointwise version of the
marginal guarantee in [the path sampler](https://github.com/mingulov/formal-research/blob/034015e00ff6108c8a1cfe0198f323dbf1564059/FormalResearch/Discrete/PathSampler.lean)
be? This is a new comparison with that theorem, not an assertion
attributed to Lee. In `FormalResearch.Discrete.Paths.Fan`,
`Atomic A p R C` asks for **one** law ν supported on satisfying
assignments such that for every coordinate subset S and every value a,

    P^w(S) ν[X_S = a] ≤ C μ[X_S = a].

P is the positive one-edge probability under independent part laws,
μ the independent product on slots, w the sum of the same distinct-
neighbor path weights as before. No division at zero, no full-support
hypothesis, no independence assumed of ν. Earlier is part 1, later
part 0 in Lean. On bipartite patterns active earlier slots cost one;
later slots cost their number of distinct earlier neighbors
(`earlier_price`, `later_price`). Repeated edges do not count twice.

### Exact constant, even against correlated laws

For t disjoint d-leaf stars (centers earlier), t ≥ 0, d ≥ 2, the least
universal C is

    (1 − u + u^d)^(−t),    u = d^(−1/(d−1)).

* `Feasible` in `FanForest.lean`
  uses the equivalent direct star coordinates: one center plus d
  leaves per factor. All slots have weight one. Its queries run over
  every center flag, subset of leaves and assignment in every factor.
  It permits two different finite alphabets and an arbitrary relation.
* `sharp`, `sharp_binary`, `finite_witness` in `FanSharp.lean` prove the
  iff for arbitrary laws and for one fixed Boolean relation (OR), plus
  a finite rejecting instance for every smaller C. In particular
  `degree_two` gives (4/3)^t. The optimum is a universal guarantee;
  the obstruction need not attain it at any single positive P.
* **Upper.** With q(x) the conditional leaf success probability and
  s = q(x)/P, tilt the center law by min(s,s^d), then draw all leaves
  independently conditioned on success. Its normalizer is at least
  1−u+u^d by the slope-one tangent at u. The same clipping function
  is at most s^k for every 1 ≤ k ≤ d. These facts pay for all leaf
  projections; the center-only test uses P min(s,s^d) ≤ q(x) ≤ 1.
  See `retains`, `weight_cap`, `sample_caps` and `tensorize`.
* **Lower.** For OR set the true-leaf probability to uP and the
  true-center probability to P(1−u)/(1−uP); density is exactly P.
  Every valid star has a true center or all leaves true. Taking all
  2^t choices covers even a joint law with arbitrary correlations:
  1 ≤ C ((1−u)/(1−uP) + u^d)^t. Send P down to zero through positive
  reciprocal integers (`pay_cover`, `binary_pay`, `obstruction`).

### Outside disjoint unions

`charge_packing` works with the literal `Atomic` definition. If there
are t vertex-disjoint two-leaf stars, with full-pattern leaf weights
at most d, the same OR cover gives

    1 ≤ C (α/P + (β/P^d)^2)^t

for true-center and true-tip probabilities α and β. Extra edges
are allowed. `fork_obstruction` proves that *any* earlier vertex with
two distinct later neighbors rules out a universal unit cap, already
at P = 1/2 with two symbols. This direction alone does not assert a
converse.

In `FanCycle.lean` the pattern `ringPattern t` for t > 0 alternates
X(j,0), Y(j,0), X(j,1), Y(j,1), X(j+1,0) modulo t. Each Y joins
its matching X and its successor (`ring_parents`); the successor
walk from (0,0) reaches every site (`walk_site`). Thus even one
connected 4t-cycle has an exponential obstruction, not just many
components. With the **same** α = 15/31, β = 1/32 and P = 1/2 for all
t, `cycle_cost` proves C ≥ (1984/1951)^t; `no_uniform_cycle_cost`
excludes any fixed C. This is a lower bound, not an optimal constant
on cycles. None of these examples violates the KL sampler, the
homomorphism inequality or a bound allowing arbitrary dependence on F.

### Verification and recovery

Rerun the pinned root commands and `python3 scripts/check_fan_caps.py`.
The latter uses exact fractions for all Boolean relations, four
marginal biases including zero and one, and d = 2,3,4 (564 positive
instances, 65,988 cylinders). An independent ordinary-cycle enumeration
checks the covers on all 7, 47, 322, 2,207 satisfying assignments at
lengths 4, 8, 12, 16 respectively. These diagnostics are not premises.
The root build (2,276 jobs), 394 named dependency checks (only propext,
Classical.choice and Quot.sound), direct imports, prohibited-token
scan and fresh replay passed locally. A combined source check against
the new cycle base c814579 also passed build (2,286 jobs), all 439
named checks, imports and the token scan; see PR CI for the merge replay.

## Pointwise path budgets II: a branching criterion

This continues the [pointwise comparison](https://github.com/mingulov/formal-research/blob/6057413b8f107182724c4ae32bf011b609ef774b/FormalResearch/Discrete/FanAtomic.lean)
above, in the same `FormalResearch.Discrete.Paths.Fan` namespace. It
does not change the earlier entropy theorem. The new comparison is
self-contained. All graph parameters count **distinct** neighbors,
not occurrences of repeated edge indices.

### Theorems checked

Let A be any finite ordered bipartite pattern. Let b count the
**earlier vertices** with at least two later neighbors. This counts
vertices, not pairs of neighbors. `Universal A C` means: for every
finite alphabet, pair of part laws and relation of positive one-edge
probability P, a single law supported on satisfying assignments obeys

    P^w(S) ν[X_S = a] ≤ C μ[X_S = a]

simultaneously for all partial assignments, where μ is the product
reference, w the original path price. Isolates, zero atom masses and
repeated edge indices are allowed. A shared alphabet is sufficient:
different alphabets embed using disjoint tags with zero mass outside
each part. The formal statement uses the shared alphabet.

1. **Exact unit threshold.** `unit_iff` and `unit_binary` in
   `FanClass.lean`: a universal C = 1 is possible **iff b = 0**.
   Equivalently, test only Boolean OR with every pair of two-letter
   laws of density 1/2. No degree bound for this iff.
2. **Exponential rate.** `fork_rate` in `FanRate.lean`: for maximum
   degree at most k in both parts, set

       D(k) = 128 (k²+1)(k+1)²,
       G(k) = (1 − 1/(64(k+1)²))^(-1).

   Then C = D(k)^(kb) always suffices; every universal C satisfies
   G(k)^b ≤ C^(2k). Thus for fixed k ≥ 2 the logarithmic loss grows
   linearly in b. These are explicit bounds, not optimal coefficients.
   `binary_uniform_lower` needs only the later degree bound. It fixes
   one pair of binary laws **depending only on k**, not on the graph.
3. **Families.** `bounded_iff_forks`: among arbitrary bounded-degree
   families (varying slot types and edge sets), a **single** finite C
   works iff b is uniformly bounded. In particular unboundedly many
   edges, components or isolated slots alone do not force any loss.
4. **Connected cycles.** `cycle_upper` in `FanDegree.lean` gives
   C = 5760^(2t) for all laws on the 4t-cycle, t > 0. Together with
   `cycle_cost` this matches the exponential order, not the base.

### Why the two bounds depend on branching

* **No forks.** Success conditioning works. Later rows have disjoint
  earlier parent sets, so their probabilities factor into moments
  M_j = E L(Y)^j of the conditional edge probability L. The scalar
  inequality (x−P)(x^j−P^j) ≥ 0 gives M_(j+1) ≥ P M_j. Delete all
  edges meeting a pin: the remaining event is independent of the pin
  by exchanging coordinates of independent copies. The deleted distinct
  edges number at most w(S), so the moment inequality pays for them.
  See `scan_mass`, `moment_step`, `independent_pin`, `count_deletions`
  and `unit_law`.
* **Lower.** Select two witnessed neighbors at each branching earlier
  vertex. A maximal disjoint subfamily has t pairs with b ≤ 2kt, since
  every accepted pair can block at most 2k roots (`many_pairs`).
  Put P = 1−1/(2(k+1)), β = (1−P)/8 and α = (P−β)/(1−β). The same
  Boolean OR cover as before gives 1 ≤ C (α/P + (β/P^k)²)^t.
  Bernoulli's inequality yields P^k ≥ 1/2, so the parenthesis is at
  most 1−(1−P)²/16 (`fee_cut`). The case k = 0 needs no division by k.
* **A simultaneous anchor.** Write d for an upper bound on the number
  of rows touching any row (counting itself), and k for maximum row
  size. For each n = 1,…,k let B_n(y) be the risk that n independent
  earlier values drawn conditionally on a common anchor y have common
  later neighborhood of mass less than ε P^n. Put s(y) = L(y)/P,
  τ = 1/(4(d+1)) and ε = 1/(32(d+1)(k+1)²). Swapping the tuple and
  anchor averages gives E[s^n B_n] ≤ ε (`risk_bound`). Since E s = 1,
  some y satisfies

      s(y) > 1−1/(2(k+1)) + (2/τ) Σ_{n=1}^k s(y)^n B_n(y).

  Therefore s(y) ≥ 1−1/(2(k+1)) and every B_n(y) ≤ τ. There is only
  **one** anchor for all sizes, with no dependence on the number of
  rows (`good_anchor`, `row_risk`).
* **Avoiding all thin rows.** Events depending on disjoint coordinates
  are independent even against joint avoidance (`independent_events`).
  A finite local lemma with retention r = 1−1/(2(d+1)) shows that
  avoiding all m active bad events costs at most 2^m. Its induction
  removes the touching events and uses τ ≤ (1−r)r^d; no division by
  zero-probability events (`local_step`, `finite_local`, `many_good`).
  The earlier density factor is at most 2^m since at most km sources
  are active. Drawing each later slot in its own common neighborhood
  now costs at most ε^(−m) on every projection. Hence `row_upper`:
  C = (4/ε)^m, where d ≤ k² at bounded degree.
* **Remove the size dependence.** Only rows meeting a branching earlier
  vertex are charged: at most kb. No edge crosses from this vertex
  region into the rest (`region_iff`). All remaining rows form a
  disjoint reverse-star forest. Combine the two samplers by cutting
  independent copies on the two disjoint regions. Cylinder probabilities
  multiply and path prices add (`glue_cap`, `reattach`, `fork_upper`).

### Checks and recovery

Rerun the pinned root commands, then
`python3 scripts/check_fork_rate.py`. This independent rational control
enumerates all 528 two-by-two and three-by-three incidence patterns for
the pair certificates, then tests 432 unit and 641 branching laws on
the smaller patterns and a fixed larger sample, including 158,535
positive projections. The cases include isolates, missing support,
rare types, asymmetric laws and mixtures of branching and free rows.
It does not enter the proof. The previous path and star scripts also
pass unchanged.

Local pinned build: 2,294 jobs; 487 named checks using only propext,
Classical.choice and Quot.sound; fresh replay, imports and prohibited
token scan passed. With the latest cycle base c814579: build, 532 named
checks, imports and scan passed; PR CI independently checks the merge.

## Pointwise path budgets III: one-sided classification and bicliques

This sharpens [the bounded-degree result](https://github.com/mingulov/formal-research/blob/45ae804da266d17e9eafa2c6902dbecd014fdbbc/FormalResearch/Discrete/FanRate.lean).
The definition of `Atomic` and the path prices have not changed. All
declarations below are in `FormalResearch.Discrete.Paths.Fan`. As
before this compares two notions of sampler control, not a purported
pointwise claim in Lee's paper.

### Only the later degree must be bounded

**Theorem.** Suppose a family of bipartite patterns has at most k
distinct earlier neighbors per later slot. No bound is assumed on
earlier degrees. A single finite pointwise factor works throughout the
family iff the number of later rows touching a branching earlier vertex
is bounded. Equivalently, the **total number of incidences at branching
earlier vertices** must be bounded. Here branching means at least two
distinct later neighbors, not two occurrences of the same edge.

* `bounded_iff_core`, `bounded_iff_incidences` in `FanOneSide.lean`
  quantify over families with arbitrary finite slot types, arbitrary
  edge index types, every pair of finite part laws and every relation
  of positive density. One law must work for all pins on each instance.
* `region_upper` gives the explicit sufficient factor
  [128 (b+1)(k+1)²]^b for at most b exceptional later rows. All other
  rows are reattached at **unit** cost as before.
* `uniform_left` in `FanUniformLeft.lean` proves that *any* such
  uniform guarantee already implies bounded earlier degree. Together
  with the earlier packing bound this gives bounded branching incidences.
  Two independent obstructions are essential to this proof.

**Spread.** For an earlier hub with D children, let L count their
distinct earlier parents, including the hub. On the equality relation
for two bits with true probabilities 3/4 and (1/4)^k / 2, the entire
neighborhood must agree. Either all D children are true, or all L
parents are false. This gives
1 ≤ 2 C (1 + 4^(−k))^(−min(D,L)) (`hub_control`).
Thus if D is large, L must be bounded. The D rows can then have at
most 2^L different parent sets.

**Multiplicity.** A row of size s ≥ 1 repeated d ≥ 2 times forces

    L_d ≤ 2^(s+1) s² C,    L_d = 1/(1 − u + u^d),    u = d^(−1/(d−1)).

`repeated_rate` in `FanRectRate.lean` requires exactly those earlier
neighbors on the selected rows, but allows **all other rows** and
arbitrary incidences there. The bound also holds with s on the right
replaced by any larger integer k. Since L_d diverges, bounded L and C
now force bounded D (`copy_count`, `spread_count`, `count_children`).

### The complete bipartite problem

For the complete bipartite K_{s,d}, with s ≥ 1 earlier vertices and
d ≥ 2 later vertices, **C = L_d suffices for every s**. In the other
direction every universal C satisfies the multiplicity bound. This is
`rectangle_rate`. Moreover `growth` in `FanAsymptotic.lean` proves
L_d log(d)/d → 1, using the explicit bounds

    (d−1)/(1+log d) ≤ L_d ≤ 1 + (d−1)/log d.

Thus for each fixed s the loss is of order d/log d. No sharp lower
constant for s > 1 is asserted. For d = 2 a single 4/3 works even as
s tends to infinity (`two_rows`, `unbounded_forks`). This disproves
the unrestricted version of the earlier **fork-count** characterization:
unboundedly many branching earlier vertices need not cost more when
the later degree bound is dropped. It does not by itself refute or
establish an unrestricted exceptional-row criterion.

**Upper proof.** Write P for edge probability, q(x) for the common
neighborhood mass of the full earlier tuple, and M = E q / P^s ≥ 1.
Tilt by g = min(q/P^s, (q/P^s)^d). Unlike the star case, the mean
of the argument need not be one: the normalizer is at least
M−1+1/L_d ≥ M/L_d (`load_level`). When any later slot is observed,
the clip pays every conditional redraw. For earlier-only pins, drop
the pinned constraints inside q; the event on the remaining coordinates
is independent of the pins. The moment ratio M_s ≥ P^j M_(s−j) pays
for the j pinned earlier slots. The extra M from this step cancels
against the stronger normalizer. See `leftLaw_cap`, `right_cost` and
`rect_upper`.

**Lower proof.** With s ≥ 2, give each earlier slot a uniform letter
from 2m letters, m ≥ s. A later slot independently forbids a uniformly
chosen m-subset, so P = 1/2. Repeated earlier letters have probability
at most s²/(2m). Off that exceptional set, the probability of avoiding
all s letters is

    binom(2m−s,m)/binom(2m,m) ≤ (1−1/(2m)) 2^(−s).

Split the satisfying event into exceptional earlier tuples, and all
other tuples meeting all d rows. In the second term both sides of the
rectangle are pinned. The price of the later pins cancels the 2^(−sd)
factor, leaving the **strict** deficit to the dth power:

    2^(−s) ≤ C [s²/(2m) + (1−1/(2m))^d].

`event_compare` and `repeated_price` justify these event comparisons
from individual cylinder bounds. `balanced_mass`, `ratio_gap` and
`collision_mass` prove the finite estimates. For s = 1 the OR
construction gives the same inequality directly (`repeated_single`).
Choose m = floor(1/(2(1−u))). If m < s the claimed comparison follows
from C ≥ 1; otherwise 1−u ≤ 1/(2m) ≤ 2(1−u) (`mesh`).

### Checks and recovery

Rerun the pinned root commands and `python3 scripts/check_rectangles.py`.
The standard-library rational diagnostic enumerates 26,256 nonzero pins
on 252 positive binary rectangles, 12 balanced incidence targets and
hub inequalities at k = 1,…,9. The four previous controls pass unchanged.
The root build (2,309 jobs), 570 named checks (only propext,
Classical.choice and Quot.sound), fresh kernel replay, import and token
checks passed locally. With cycle base c814579: build (2,319 jobs),
615 named checks, imports and token scan passed; PR CI checks the merge.

## Pointwise path budgets IV: sharp leading constant for growing rectangles

This sharpens [the preceding lower bound](https://github.com/mingulov/formal-research/commit/9a59a95d6b4a1afd2c40187af0b26a83d170b8db).
The statements concern the same universal **pointwise** problem as
above, not an extra hypothesis or conclusion of Lee's Problem 6.3.

Let C(s,d) be the infimum of all universal factors for K_{s,d},
oriented from s earlier slots to d later slots. In each finite
instance (arbitrary two part laws and positive-density relation),
**one** supported sampler must satisfy **all** cylinder bounds.
With edge density p, pinning i earlier and j later active slots
allows density ratio at most C p^(−i−sj) relative to the product
prior. Labels and pins of zero probability are included. Unused
slots of the common padded domain remain isolated.

**Theorem.** For every integer sequence s=s(d) eventually positive
and satisfying s/log d → 0,

    C(s,d) log d / d → 1.

* `optimal` in [FanOptimal](FormalResearch/Discrete/FanOptimal.lean)
  is the real infimum of `Universal A C`. No attainment or exchange
  of the quantifiers over instances and samplers is assumed.
* `rectangle_leading` is uniform, for any labeling or repeated edge
  indices. For every ε>0 there exist δ>0 and N≥2 such that if d≥N,
  1≤s≤δ log d, then every universal cap is ≥(1−ε)d/log d and
  (1+ε)d/log d is itself universal. The upper proof uses the earlier
  exact cap L_d; its optimality at s>1 and finite d is not asserted.
* [FanLeading](FormalResearch/Discrete/FanLeading.lean)
  `biclique_growth` gives the displayed limit on the explicit complete
  pattern, `fixed_biclique` the fixed-s corollary.
* The lower bound works even if the rectangle is part of a larger
  pattern, provided those d later rows have **exactly** the same
  s parents. For any 0<p<1 and any universal factor C, we prove

      d(1−p) ≤ C [log d − s log p + 1−p].

  See [FanMarkLog](FormalResearch/Discrete/FanMarkLog.lean)
  `repeated_log`. In particular d ≤ 2 C (log d + s + 1)
  (`broad_lower`), so s=O(log d) already gives order d/log d.
  The exact transition for wider rectangles is not claimed.

### A single cheap pin rather than s expensive pins

Fix p and 0<v≤1. Let b=pv and w=p(1−v)/(1−pv). Each earlier slot
has an independent uniform letter among 2m letters, and independently
is flagged with probability w. Each later slot permits every flagged
entry, and otherwise tests the letter against a random subset with
independent inclusion probability b. The edge density is w+(1−w)b=p.
See [FanBadge](FormalResearch/Discrete/FanBadge.lean) and
[FanMark](FormalResearch/Discrete/FanMark.lean).

A supported assignment lies in at least one of three events:

1. Some earlier entry is flagged. Pin **only this slot**, with total
   cost at most C s w/p. Charging all s slots would introduce an
   unnecessary factor p^(1−s).
2. Two letters agree. Charge the full earlier tuple, at most
   C p^(−s) s²/(2m). The coarser price suffices since m is still free.
3. No flags and all letters distinct. Each later slot then meets all
   s constraints with prior probability b^s. Pin every active slot,
   at cost at most C p^(−s−sd) b^(sd).

[FanTagCap](FormalResearch/Discrete/FanTagCap.lean) `split_charge`
lifts the cylinder tests to these events. [FanMarkLimit](FormalResearch/Discrete/FanMarkLimit.lean)
`finite_mark`, `repeated_mark` take m→∞ only **after** fixing the
pattern and probabilities, giving

    1 ≤ C [s(1−v)/(1−pv) + v^(sd)/p^s].

No infinite alphabet is an input. Set
v=exp(−(log d − s log p)/(sd)). The second term is 1/d; the first
is at most (log d − s log p)/(d(1−p)). For the uniform statement fix
p=min(ε/3,1/2), require log d ≥ 1/p and s ≤ p log d/(−log p).
Then (1−3p)d ≤ C log d. See [FanWindow](FormalResearch/Discrete/FanWindow.lean).

### Checks and recovery

Rerun the pinned root commands and `python3 -B scripts/check_tagged.py`.
This separate rational enumeration constructs a pin cover of every
satisfying assignment and checks all nonzero cylinders of the clipped
upper law: 16 instances, 19,264 satisfying assignments, 44,520 pins.
It also tests five finite parameter choices without enumerating the
large alphabets. At s=8,d=2048 the exact finite lower bound exceeds
78; the full-earlier price on the flagged event would not even
certify a loss above 1. The script is diagnostic, not trusted by Lean.
Earlier controls were rerun. Local build: 2,317 jobs, 593 named
checks with only propext, Classical.choice and Quot.sound, fresh
replay, imports and prohibited-token scan passed. The combined build
with the cycle draft at a74fd95 passed (2,366 jobs, 770 named checks).

## Pointwise path budgets V: the rectangle at prescribed density

This section fixes the **relation density** p in (0,1). The constant
C_p(s,d) is the infimum of all simultaneous cylinder factors valid
at exactly that density on K_{s,d}. The law itself is allowed to
depend on the instance, not on the pin. The previous section took
the worst case over densities; its sharp growing-width result does
not answer this question. The statements below are self-contained
extensions of the definitions at commit 6a287dbe160f920a4c20e06b0e0fdae870f25657.
They use no additional facts about the source problem.

### Results and scope

For s,d ≥ 2 set Q = log d − s log p, A = (s−1)(d−1), and take the
positive root δ determined by

    δ^(d−1) = p^s ((A−1)/A)^(A−1) / (d−1),      0^0 = 1.

With L_d the star factor, [FanAtDensity](FormalResearch/Discrete/FanAtDensity.lean)
`rectangular_cost`, `biclique_cost` prove

    max(1, (1−p)d/(Q+1−p)) ≤ C_p(s,d) ≤ min(L_d, 1/(1−δ)).

The upper bound is constructive. The lower bound uses the same
finite flagged targets as before; [FanMarkLimit](FormalResearch/Discrete/FanMarkLimit.lean)
`AtDensity`, `finite_mark_at`, `repeated_mark_at` and
[FanMarkLog](FormalResearch/Discrete/FanMarkLog.lean) `repeated_log_at`
check that they keep p **exactly** fixed. The previous universal
theorems remain corollaries. No attainment of the infimum is assumed.

* [FanPressure](FormalResearch/Discrete/FanPressure.lean) `price_distance`:
  (C_p−1)(log(d−1)−s log p) ≤ d−1.
* [FanFixedPrice](FormalResearch/Discrete/FanFixedPrice.lean) `fixed_density`:
  C_p(s,d) is within positive p-dependent factors of
  **1+d/(log d+s)** simultaneously for all s,d ≥ 2. In particular,
  it stays bounded for s at least proportional to d.
* [FanVariablePrice](FormalResearch/Discrete/FanVariablePrice.lean)
  `price_tends_one`: even when p varies, if s log(1/p)/d → ∞ then
  C_p → 1. This includes fixed d with s → ∞ at fixed p.
  `price_asymptotic`: if d → ∞, p → 0 and Q = o(d), then C_p Q/d → 1.
  The squeeze pays only L_d/d on either side in addition to p and Q/d.

The fixed-density equivalence is **not** asserted uniformly as p → 1.
Neither this statement nor the varying-density limits settle the
unrestricted large-width sharp constant.

### Why use two column weights?

Write D_y for the chance that the earlier letter accepts y and
t_y=max(p,D_y)/p. Give column y weights

    v_y = (1+s(t_y−1))/t_y^s,        h_y = max(p,D_y)^(−s/d).

For an iid earlier tuple X let L and R be the later prior mass of
columns accepting all s letters, weighted by v and h respectively
and each divided by p^s. Set g=min(L,R^d). Tilt the earlier prior by
g, then draw the d active later slots independently from the common
neighborhood weighted by h. Inactive slots do not change.

1. [FanTwoWeights](FormalResearch/Discrete/FanTwoWeights.lean)
   and [FanInterpolation](FormalResearch/Discrete/FanInterpolation.lean):
   v ≤ 1 and v(D/p)^s ≥ 1+s(D/p−1). Thus M=E L ≥ 1.
   Every shorter weighted moment E[v(D/p)^k], 0 ≤ k ≤ s, is ≤ M.
   [FanWeightedSlice](FormalResearch/Discrete/FanWeightedSlice.lean)
   proves the averaging and deletion identities, including zero masses.
2. [FanWidth](FormalResearch/Discrete/FanWidth.lean):
   with x=(1+s(t−1))/t, y=1/t we have (d−1)x+Ay=d−1+A.
   Weighted AM–GM gives x^d y^(A−1) ≤ (d/(d−1))^d ((A−1)/A)^(A−1).
   Keeping both dimensions matters: for d=2 and s≥3 the shape
   multiplier in δ is at most 1/2, not the width-two value 1.
   [FanAllowance](FormalResearch/Discrete/FanAllowance.lean)
   takes z^d=δ/(d−1). The scalar inequality gives v ≤ d z^(d−1) h;
   the tangent at z gives g ≥ L−δ. Thus
   [FanNormalizer](FormalResearch/Discrete/FanNormalizer.lean)
   obtains E g ≥ M−δ ≥ (1−δ)M.
3. [FanDualLaw](FormalResearch/Discrete/FanDualLaw.lean) constructs
   one supported law. With only j active earlier pins,
   [FanDualLeft](FormalResearch/Discrete/FanDualLeft.lean) deletes
   the j conditions from L and uses the shorter moment bound.
   The price p^(−j) and the factor M cancel before the final loss.
4. With k ≥ 1 active later pins we have L ≤ R, hence g ≤ R^k.
   Let D be the smallest degree of a pinned later letter. All s−j
   free earlier letters must accept this one. After the path prices,
   the remaining factor is at most

       p^j D^(s−j) max(p,D)^(−sk/d) ≤ 1.

   See [FanDualRight](FormalResearch/Discrete/FanDualRight.lean)
   and [FanMixed](FormalResearch/Discrete/FanMixed.lean).
   There is no distinctness assumption on the letters.

### Checks and recovery

Rerun the pinned root commands and `python3 -B scripts/check_density.py`.
The separate enumeration uses s divisible by d so all probabilities
are rational. It checks all partial pin orbits on 624 instances
(87,208 orbits), including zero prior weights, and checks the
intercept after powering. This control is not used in the proof.
All six previous path and pointwise scripts passed again.
Local build: 2,331 jobs, 660 named checks with only propext,
Classical.choice and Quot.sound, imports, prohibited-token scan
and fresh replay passed. Combined build with the cycle draft at
e8dddf5: 2,781 jobs and 921 named checks.

## Pointwise path budgets VI: the sharp coefficient at given density

This closes the leading-constant gap in the previous section for
s=o(log d). In contrast to just taking the worst density, the
coefficient is **1−p**. It is not necessary to assume a regular
relation. The input definitions, flagged lower examples and
two-weight estimate are those at d760b029e468fe3aea95b8e2dfd6eed1b9a10a9e.
The additional derivation here is self-contained.

### Statements

Let s=s(d) be a positive integer width with s/log d → 0. For every
fixed ρ>0, uniformly for ρ ≤ p < 1,

    C_p(s,d) log d/d = 1−p + o(1).

In particular, at every fixed 0<p<1 the ratio of C_p(s,d) to
(1−p)d/log d tends to one, even when s grows. For s eventually at
least two, put Q = log d + s log(1/p). Uniformly over **all**
0<p<1, for each ε>0 and all sufficiently large d,

    −ε < C_p(s,d) Q/d − (1−p) < ε + Q/d.

Thus C_p Q/d = 1−p+o(1) even at varying densities whenever Q=o(d).
See [FanCoefficient](FormalResearch/Discrete/FanCoefficient.lean)
`price_uniform_above`, `fixed_coefficient`, `price_uniform_all`,
`variable_coefficient`. Errors are absolute; they do not give
relative precision as p tends to one. The second statement requires
at least two earlier letters, not just one.

### Why the earlier estimate loses a factor

For an iid earlier tuple X put q(X)=volume(X)/p^s, using the
unweighted common neighborhood. Let M=E q ≥ 1 and
Z=E g with g=min(q,q^d). The clipped law already constructed
suffices at factor M/Z: [FanRectUpper](FormalResearch/Discrete/FanRectUpper.lean)
`rect_atomic_at` now exposes the normalizer explicitly. The previous
entry points keep their original statements. A bound based only on
q ≤ p^(−s) is too crude. Instead show that the contribution well
above 1/p is negligible precisely when Z is small.

1. For 0<η≤1/8 call q exceptional if p q > 1+4η. For each earlier
   position i let w_i(X) be the average of g after refreshing just
   position i from its prior. Then w_i omits i and E w_i=Z.
   If s≥2 the column defect t^s−1−s(t−1) ≥ (t−1)^2, with t=D_y/p,
   has mean M−1 ≤ Z. A column common to X survives the refresh with
   probability at least D_y. Thus [FanDebit](FormalResearch/Discrete/FanDebit.lean)
   and [FanResponse](FormalResearch/Discrete/FanResponse.lean) give

       η p(1−η) q ≤ η (w_i + 1) + Z/p^s.

   If Z ≤ (η²p)^s then Z/p^s ≤ η^4. On every exceptional tuple
   this forces **all** w_i ≥ η p q. For s=1 there is no exception.
2. Let f=q on the exceptional set and zero elsewhere. Then
   f^(s−1) ≤ ∏_i (w_i/(ηp)). By functional Loomis–Whitney
   (E f)^(s−1) ≤ (Z/(ηp))^s, so E f ≤ η Z. See
   [FanTail](FormalResearch/Discrete/FanTail.lean) `overflow_small`.
   Bounding just the probability of the set before multiplying by
   p^(−s) would lose too much for growing s.
   [FanHolder](FormalResearch/Discrete/FanHolder.lean),
   [FanRefresh](FormalResearch/Discrete/FanRefresh.lean) and
   [FanLoomis](FormalResearch/Discrete/FanLoomis.lean) prove the
   finite weighted inequality from scratch: resample the letters
   successively, applying Hölder to only the s−1 varying factors.
3. Put R=1/L_d and τ=1/(η(d−1)). The tangent inequality at the
   rescaled argument q/(1+τ), with (1+τ)^(d−1) ≥ 1/η, yields

       q−1+R−τ ≤ (1−p+5η)g + f          when R ≤ η.

   On averaging and using M≥1, (R−τ)M ≤ (1−p+6η)Z. When Z is
   larger use M≤1+Z instead; when p≤η use the original star bound.
   [FanRent](FormalResearch/Discrete/FanRent.lean),
   [FanSavings](FormalResearch/Discrete/FanSavings.lean) and
   [FanScarcity](FormalResearch/Discrete/FanScarcity.lean)
   `uniform_rent` give the finite estimate

       2R ≤ η^(3s+1)  ⇒  C_p R ≤ 1−p+6η + L_d τ.

4. [FanLogLoss](FormalResearch/Discrete/FanLogLoss.lean) proves
   log L_d / log d → 1, so that last hypothesis holds eventually
   for every fixed η>0. [FanFlanks](FormalResearch/Discrete/FanFlanks.lean)
   combines the estimate with the tagged lower bound. For p<η
   the two-weight bound absorbs the change of normalization to Q
   at cost at most η + Q/d + L_d/d. No density-dependent exchange
   of limits is required.

### Checks and recovery

Rerun the root build and audit commands, then
`python3 -B scripts/check_projections.py`. The independent exact
checks cover 540 finite laws and dimensions, 15,542 tuples and
2,635 positive-probability exceptional tuples. A separate large
example with m=2^72 equally likely letters, uniform half-subsets
as columns, s=3 and d=72m has nonzero exceptional mass and meets
the very small Z hypothesis. Its three equality patterns allow
exact bounds without constructing the giant alphabet. A common
Bernoulli indicator on every face fails the inequality if the
missing-coordinate condition is removed. None of these tests
enter Lean. All seven previous path and pointwise controls passed.
Local build: 2,343 jobs, 710 named checks within the three-axiom
allowlist, imports, prohibited-token scan and fresh replay passed.
Combined build with e8dddf5: 2,793 jobs, 971 named checks.

## Pointwise path budgets VII: relative precision near one

The previous additive result can lose the entire correction when
p→1. Here the quantity being estimated is **C_p(s,d)−1** itself.
This is a self-contained extension of the rectangle law at
99ac498b90b7b05b0bd925e4906c0b4c5c8eb758. Continue to require
s ≥ 1, d ≥ 2 and 0<p<1; write H=1/C_p(s,d).

### Results

* [FanDense](FormalResearch/Discrete/FanDense.lean)
  `near_complete`: whenever sd(1−p) → 0,

      C_p(s,d)−1 ∼ s(d−1)(1−p).

  Both dimensions may vary arbitrarily or remain fixed. More
  precisely, if sd(1−p) ≤ η² with 0<η≤1/2, the ratio lies between
  1−6η and 1+2η (`price_near_one`).
* **One center, every density.** Let u be the unique root in (0,1)
  of d u^(d−1) − (d−1)p u^d = 1 and put Δ=(d−1)(1−p)u^d.
  [FanStarProfile](FormalResearch/Discrete/FanStarProfile.lean)
  `star_profile` proves

      1−Δ ≤ 1/C_p(1,d) ≤ 1−Δ + Δ/(d−1).

  Thus, with the original star constant L_d,
  [FanRelative](FormalResearch/Discrete/FanRelative.lean)
  `star_error`, `star_uniform`, `star_relative` give

      1−L_d/(d−1) ≤ (C_p(1,d)−1) / (Δ/(1−Δ)) ≤ 1.

  The ratio tends to one uniformly over **all** 0<p<1 as d→∞.
  No lower bound on 1−p, or on p, is needed.
* [FanORGap](FormalResearch/Discrete/FanORGap.lean)
  `positive_price`: C_p(s,d)>1 strictly for every finite s,d in
  the stated range, despite the limits tending to one in some
  regimes. In fact 1−H ≥ v^d for the positive v satisfying
  v^(d−1)=s(1−p)p^(s−1)/4.

These are not exact finite optimum claims. The one-center relative
profile does not assert a matching lower bound for wider rectangles.

### Two upper bounds from the same clipped law

As before q=volume/p^s, M=E q≥1, g=min(q,q^d). Put B=p^s.
Because Bq≤1 we have g≥B^(d−1)q^d, so the tangent at one yields
E g≥B^(d−1) M, hence H≥B^(d−1). More generally any line
W+L(q−1) below g on [0,1/B] with W≤L gives H≥W. This is
[FanLine](FormalResearch/Discrete/FanLine.lean) `price_from_line`,
`dense_upper`.

For the sharper bound, take the tangent to q^d passing through
(1/B,1/B); the contact point is the root above with p replaced by B.
[FanContact](FormalResearch/Discrete/FanContact.lean) proves
existence and uniqueness, including strict monotonicity on (0,1).
[FanProfile](FormalResearch/Discrete/FanProfile.lean)
`contact_line`, `profile_upper` prove H≥1−Δ(d,B) for every width.
The chord formula is

    1−Δ(d,B) = [1−u+(1−B)u^d]/(1−Bu).

### Matching witnesses and the importance of mixed pins

Use binary OR with earlier and later true probabilities w,z such
that p=w+(1−w)z. Either all earlier letters are true or all later
letters are true. For the second event, one may alternatively pin
the earlier tuple too and pay only for its complement of the first
event. [FanORCover](FormalResearch/Discrete/FanORCover.lean) and
[FanORFloor](FormalResearch/Discrete/FanORFloor.lean) give both
constraints on the **same** instance, with no assumption that
the infimum is attained:

    B H ≤ w^s + B (z/B)^d,
    B H ≤ w^s + (1−w^s)(z/B)^d.

For s=1 take z=pu, w=p(1−u)/(1−pu). Give the constraints weights
1−p and p. After division by p, the result is the chord formula
plus exactly (1−p)u^d. Neither constraint by itself always suffices.

For arbitrary width near completeness set E=sd(1−p)≤η²,
z=1−η/d and w=1−E/(sη). These are valid biases at density exactly p.
The mixed cover gives

    1−BH ≥ (1−w^s)(1−(z/B)^d) ≥ E(1−3η).

Indeed 1−w^s ≥ (E/η)(1−η) by the quadratic union estimate,
and 1−(z/B)^d ≥ B^d−z^d ≥ η(1−η)−E. Subtract the cost
1−B≤s(1−p) and use E≤2s(d−1)(1−p).
[FanRare](FormalResearch/Discrete/FanRare.lean) and
[FanDrop](FormalResearch/Discrete/FanDrop.lean) formalize this
argument and its finite error estimates.

### Checks and recovery

Rerun the root commands and `python3 -B scripts/check_contact.py`.
The exact independent check chooses rational u first and solves
for p, avoiding numerical roots. It tests 235 contacts and all
29,067 Boolean pin orbits of the exhibited one-center laws. The
later-only cover misses the claimed ceiling in 165 cases and the
mixed-only cover misses in the remaining 70. There are also 120
two-scale parameter tests. The scripts do not enter the proof.
All eight earlier pointwise and path checks passed. Local build:
2,354 jobs, 748 named checks within the three-axiom allowlist,
imports, prohibited-token scan and fresh replay passed. Combined
build with e8dddf5: 2,804 jobs and 1,009 named checks.

## Pointwise path budgets VIII: a sparse complement

This extends e6dfc4d4cd3b08cb1feb13321bcc4ee8a7a67177. Keep
s ≥ 1 and d ≥ 2. At density 0<p<1 write X=d(1−p). When
X → ∞, p^s → 1 and s log(2s) = o(log X),

    C_p(s,d) ∼ X / log X.

In particular this holds at every fixed positive width with p → 1
and d(1−p) → ∞. See [FanTransition](FormalResearch/Discrete/FanTransition.lean)
`scale_transition` and `fixed_width_transition`. Unlike an
additive o(1) bound on C_p log d/d, this determines the relative
scale. The log really is log X, not log d: p=1−2^(−k²) and
d=2^(k²+k) give a diverging ratio log d / log X = k+1. The
hypotheses do not cover the critical window with X bounded.

### Proof

Let q be the common-neighborhood volume divided by B=p^s,
g=min(q,q^d), Z=E g, M=E q≥1. Put a=(1−p)/B. For any tuple
q−1 ≤ s a g. Moreover, refreshing any one earlier letter can
decrease the expected value of q by at most a: a common later
letter is lost only if this fresh pair misses. No degree
regularity is needed. Thus if q−1>(1+η)a for a tolerance
0<η≤1, **every** one-letter conditional mean of g exceeds η/s.
The threshold no longer depends on the tiny missing density.
The weighted Loomis–Whitney bound gives

    Pr(q−1>(1+η)a) ≤ (s Z/η)^(s/(s−1)) ≤ η Z/s

when Z≤((η/s)^2)^s; the exceptional set is empty when s=1.
See [FanStep](FormalResearch/Discrete/FanStep.lean) and
[FanSpike](FormalResearch/Discrete/FanSpike.lean).

Take L=log(η X)>0 and W=L/(d−1+L). The tangent to q^d at u,
where η X u^(d−1)=1, and W≤1−u give

    q−1+W ≤ (1+2η) a g + s a · 1_{q−1>(1+η)a}.

Averaging yields W M≤(1+3η)a Z. For Z larger than the threshold
above use M≤1+Z and W≤ηa instead, provided 2W≤a((η/s)^2)^s.
This holds if 4 log X≤X((η/s)^2)^s, eventually true for each
fixed η. See [FanPortion](FormalResearch/Discrete/FanPortion.lean),
[FanSpikeCost](FormalResearch/Discrete/FanSpikeCost.lean)
and [FanMoving](FormalResearch/Discrete/FanMoving.lean).

The tagged test with v=exp[−(log X−log B)/(sd)] now charges
the fully ordinary case at 1/X instead of 1/d. This yields
C_p≥X/(log X−log B+1). The upper bound from the clipping
sampler gives

    C_p log X / X ≤ (1+3η)(1+log X/X) / (B(1+log η/log X)).

See [FanSpikeFloor](FormalResearch/Discrete/FanSpikeFloor.lean)
and [FanNormCost](FormalResearch/Discrete/FanNormCost.lean).
Let X tend to infinity and then η decrease to zero.

### Checks and recovery

Rerun the root commands and `python3 -B scripts/check_missing.py`.
Exact rational controls test 248 laws, 7,440 tuples, 757 exceptional
tuples and 54 finite scale brackets on the diverging-log-ratio
family, using an elementary series enclosure for log 2. All nine
earlier scripts passed. Local build: 2,362 jobs, 771 named checks
within the three-axiom allowlist, imports, prohibited-token scan
and fresh replay passed. Combined build with e8dddf5: 2,812 jobs
and 1,032 named checks. No computation is used as a proof step.

## Pointwise path budgets IX: the critical window as an iid extremum

Let L=sd(1−p) be the total expected number of missing pairs
before conditioning. For **every** s≥1, d≥2 and 0<p<1,

    |1/C_p(s,d) − Ψ_s(L)| ≤ L(L+2)/d.

Here Ψ_s(L) is the infimum of

    E min(1, exp(L−V₁−⋯−V_s))

over iid nonnegative real variables with a **finite** law and
E V₁=L/s. Their support size and maximum are unrestricted.
See [FanIIDValue](FormalResearch/Discrete/FanIIDValue.lean)
`iidValue` and [FanVariational](FormalResearch/Discrete/FanVariational.lean)
`critical_window`. This replaces an extremum over relations, two
target laws and all simultaneous pin inequalities by a scalar
iid problem with no dependence on d. No infinite law or exchange
of infima and limits is assumed.

* Uniformly over widths and bounded L, the inverse-price error
  is O(1/d); the bound even vanishes for L=o(√d).
* For every s, Ψ_s is nonincreasing, one-Lipschitz and at least
  1/(1+L). Thus for **fixed** s, d→∞ and sd(1−p)→λ≥0 the price
  converges to 1/Ψ_s(λ). See [FanValueRegular](FormalResearch/Discrete/FanValueRegular.lean)
  and [FanCriticalLimit](FormalResearch/Discrete/FanCriticalLimit.lean).
* If s=1 and λ>0, take t>0 satisfying exp(t)=1+λ+t. Then the
  limit is **exp(t)/(1+t)**. For every s the scalar payoff lies
  above the line 1−exp(−t) ΣVᵢ. For s=1 this is attained in
  expectation by the two-point law on 0 and λ+t with that mean.
  See [FanOneLimit](FormalResearch/Discrete/FanOneLimit.lean).
  The variational theorem itself makes no claim that a two-point
  law always solves the many-center problem.

### Why the lower bound is uniform

Write B=p^s and let r(x) be the acceptance probability of an
earlier letter x against one later draw. Give x the jump
V=d(1−r(x)). On a tuple of independent earlier letters write
S=ΣVᵢ and φ=min(1,exp(L−S)). The common volume u is at least
1−S/d by the union bound. Bernoulli and exp(t)≥1+t give

    u^d exp(S) ≥ 1−S²/d,     B^d exp(L) ≤ 1.

Since S φ≤L+1, the actual clipped load g=min(u/B,(u/B)^d)
satisfies g≥φ−(L+1)S/d. This uses only the first moment of S,
so rare large jumps cost no extra term. Therefore

    Z=E g ≥ Ψ_s(L)−L(L+1)/d.

The established rectangle sampler costs M/Z with M=E(u/B).
As 1≤M≤1/B and 1−B≤L/d, this proves the required floor on
the inverse price. See [FanExpTransfer](FormalResearch/Discrete/FanExpTransfer.lean),
[FanVacancy](FormalResearch/Discrete/FanVacancy.lean)
and [FanIIDFloor](FormalResearch/Discrete/FanIIDFloor.lean).

### Why an arbitrary iid test can be realized

Start with any admissible finite law. Accept a type with probability
q=c·max(0,1−V/d), choosing c≤1 to restore mean p. In particular
this handles V>d without changing the density constraint.
Attach an independent uniform identifier from 2m possibilities to
each earlier letter. A later letter is a product table of independent
permissions keyed by (identifier,type). Then q^d≤exp(−V).
If the identifiers are distinct the common volume u is the product
of the individual q's, so u^d≤exp(−S).

For any admissible distortion C, charge each earlier tuple either
at its full earlier pin or at the union of its satisfying full pins,
whichever costs less. This is a covering bound, not an independence
assumption on the sampler. It gives

    B B^d ≤ C E min(B^d,u^d).

Multiply by exp(L). Off identifier collisions the integrand is now
at most φ and on collisions at most 1. The collision probability is
at most s²/(2m). Let m increase at fixed s,d,p, retaining only an
inequality for numbers. Hence B B^d exp(L)/C_p≤Ψ_s(L).
Finally 1−B^d exp(L)≤L(1−p), also by Bernoulli.
See [FanMixedTest](FormalResearch/Discrete/FanMixedTest.lean),
[FanMaskLaw](FormalResearch/Discrete/FanMaskLaw.lean),
[FanMaskVolume](FormalResearch/Discrete/FanMaskVolume.lean),
[FanMaskExp](FormalResearch/Discrete/FanMaskExp.lean) and
[FanMaskTest](FormalResearch/Discrete/FanMaskTest.lean).

### Checks and recovery

Rerun the root commands and `python3 -B scripts/check_critical.py`.
This separate exact calculation encloses exponentials by rational
Taylor bounds. It checks all 7,440 tuples of 248 unstructured
targets and explicitly enumerates permission tables for 36 test
cases, 12 requiring the rescaling for jumps larger than d. There
are 2,052 test tuples, 1,176 with distinct keys. All ten earlier
scripts passed. Local build: 2,375 jobs, 820 named checks within
the three-axiom allowlist, imports, prohibited-token scan and fresh
replay passed. Combined build with e8dddf5: 2,825 jobs and 1,081
named checks. No numerical estimate enters the Lean argument.

## Pointwise path budgets X: solving the iid problem on a window

This extends 10b8b930a5132f52ea98650f5a661985f118ec81. For
each integer s≥1 and **0<L≤1/4**, the variational value above
is an attained minimum of a single real function:

    Ψ_s(L) = min_{x ≥ L} F_s(L,x),
    F_s(L,x) = exp(L)·(1−b+b exp(−x))^s − (exp(L)−1)·(1−b)^s,
    b = L/(s x).

There is a minimizer in [L,2). The law takes the value x with
probability b and zero otherwise. One nonzero value is enough
to reach the threshold. In particular **for arbitrary varying
widths** the same elementary minimum, with L=sd(1−p)≤1/4, gives
the inverse price to additive error L(L+2)/d. At fixed s and
L→λ∈(0,1/4], d→∞, the limiting price is its reciprocal at λ.
See [FanSoftWindow](FormalResearch/Discrete/FanSoftWindow.lean)
`iid_binary`, `critical_binary` and `limit_binary`.

The one-hit condition is essential. For s≥2 and **L≥24s**,

    Ψ_s(L) < 7/32,          F_s(L,x) ≥ 1/4  for every x ≥ L.

Indeed the chance of no hit is at least (1−1/s)^s≥1/4 in every
one-hit test. Instead take the value (L+4)/s with probability
L/(L+4); all draws hitting has probability >5/6 and gives payoff
exp(−4)≤1/16. See [FanHitBarrier](FormalResearch/Discrete/FanHitBarrier.lean)
and [FanMultiHit](FormalResearch/Discrete/FanMultiHit.lean)
`not_one_hit`. This does **not** preclude a two-point optimizer
with a smaller positive value. No exact transition point or
uniqueness claim is needed.

### Reduction on a finite support

Write S=ΣVᵢ, g(t)=1−min(1,exp(L−t)), G=E g(S) and U=E min(S,L).
Suppose 2G>L. Adjoin zero to the input alphabet and maximize G
over probability weights on this fixed finite set preserving mean.
Only a closed subset of a finite cube is used. Write

    T(v) = Σᵢ E g(S−Vᵢ+v).

This is the derivative coefficient for the mass at v. Moving
a small amount from a live v>0 to a mixture of zero and w≥v
shows (T(v)−T(0))/v ≥ (T(w)−T(0))/w. See
[FanProductVariation](FormalResearch/Discrete/FanProductVariation.lean),
[FanSimplex](FormalResearch/Discrete/FanSimplex.lean)
and [FanAtomMove](FormalResearch/Discrete/FanAtomMove.lean).

A low v∈(0,L] satisfies L(T(v)−T(0)) ≤ s U v. This follows
pointwise by comparing g(t+v)−g(t) with v min(t,L)/L.
But averaging T over a fresh draw V gives

    E T(V)−T(0) ≥ 2G−L+U > U.

To see it, on S>L set y=S−L. Deleting the i-th jump loses
at least exp(−y) min(Vᵢ,y), whose sum is at least y exp(−y).
Use y exp(−y)≥2(1−exp(−y))−y. Thus a live low atom would force
**all** rates below the required average: the other low atoms
by the same pointwise argument, and higher atoms by the allowed
mass move. See [FanSoftGap](FormalResearch/Discrete/FanSoftGap.lean),
[FanErase](FormalResearch/Discrete/FanErase.lean),
[FanResponseCost](FormalResearch/Discrete/FanResponseCost.lean)
and [FanNoSmall](FormalResearch/Discrete/FanNoSmall.lean).

With only large positive jumps remaining, the expected payoff
is exp(L)(E exp(−V))^s − (exp(L)−1)Pr(V=0)^s. Replacing the
positive jumps by their conditional mean cannot increase this
quantity. A one-hit law gains at most L/x, so a competitive one
has x<2. Compact minimization on [L,2] now proves the formula
whenever **any** input beats the half-mean benchmark. See
[FanAtomTrial](FormalResearch/Discrete/FanAtomTrial.lean),
[FanMergeJumps](FormalResearch/Discrete/FanMergeJumps.lean)
and [FanSoftOptimum](FormalResearch/Discrete/FanSoftOptimum.lean).

### A uniform benchmark

For x=4/5 put a=1−exp(−x), b=L/(s x). Then a²≥1−exp(−L).
For 0≤a,b≤1, the binomial defect satisfies

    exp(−sab)−(1−ab)^s ≥ a² [exp(−sb)−(1−b)^s].

First prove the case s=1 by differentiating in b and applying
the exponential chord inequality. Then factor a difference of
s-th powers; all geometric terms increase on decreasing b.
Therefore F_s(L,4/5) is at most

    exp(5L/16) − (exp(L)−1) exp(−5L/4) < 1−L/2.

The last step uses chords and four explicit Taylor enclosures.
See [FanPoissonGap](FormalResearch/Discrete/FanPoissonGap.lean)
and [FanSoftConstants](FormalResearch/Discrete/FanSoftConstants.lean).

### Checks and recovery

Rerun the root commands and `python3 -B scripts/check_soft.py`.
This separate rational test checks 60 product derivatives against
finite differences, 120 strict improvements under mean-preserving
moves and a multiple-hit separation in 99 widths. All eleven earlier
scripts passed. Local build: 2,390 jobs, 864 named checks within the
three-axiom allowlist, imports, prohibited-token scan and fresh replay
passed. Combined build with e8dddf5: 2,840 jobs, 1,125 named checks.


## Pointwise path budgets XI: exact finite stars at every density

This extends d10a932301684a06fb39d93ec4bf0f716b864721. The
fixed-p **one-center** price now has an exact formula at all
finite d≥2, not just an asymptotic approximation:

    1/C_p(1,d) = min_{0≤q≤1} [a₀/p + min(1,(1−a₀)/p) q^d],
    a₀ = (p−p q)/(1−p q),       0<p<1.

[FanStarExact](FormalResearch/Discrete/FanStarExact.lean)
`star_budget_iff` characterizes the admissible caps themselves.
[FanOrMinimum](FormalResearch/Discrete/FanOrMinimum.lean)
`exact_star` proves that both the displayed minimum and the
optimal sampling cap are attained. Its `star_or_attains` gives
**one binary OR instance** at the prescribed density whose
full feasible interval is exactly [C_p(1,d),∞). This concerns
one law controlling every cylinder. Neither the finite target
alphabet nor the relation nor the two input priors are fixed
in the optimization; the supported sampler need not be a product.
The sufficient direction also allows isolated sites. This does
not identify a particular minimizing branch of the minimum or
assert a comparable binary reduction with several active centers
sharing the same leaves.

### Why these two terms?

Use OR with high earlier letter of mass a₀, and later true
letter of mass p q. The high row is covered by one earlier
pin. All other outcomes require every leaf true. Cover these
with a leaves-only pin or include the low row as well. This
gives both bounds in [FanOrTest](FormalResearch/Discrete/FanOrTest.lean).
The harder direction is simultaneously paying all the intermediate
pins of a completely arbitrary relation.

Fix later law β. First take just two earlier letters, the high
of mass a, with acceptance sets H,F of masses c>p>b respectively.
Thus p=a c+(1−a)b and a≥a₀ at q=b/p. No nesting is assumed.
If a≥p, the high row alone with independent β conditioned on H
works at cap 1. Otherwise b>0. Write

    A = a/p,   B = (1−a)/p,    u = min(1,d(c−p)/b),
    y = min(B,1−A+A u,(1−A)/q^d).

Offer mass A to the high row and up to y q^d to the low one.
The displayed maximal total is at least the global minimum. The
Lean construction only uses the needed part of the low offer:
replace y by max(0,(W−A)/q^d) for a requested feasible floor W.
The only extra obstruction would be y=1−A+A u < min(1,B). In that case A u q=d B(1−q) and
1−A ≤ B q^(d−1), forcing A+(1−A+A u)q^d ≥ 1. For each k≤d,
the chord bound for the powers of q gives

    A(1−k u/d) + y q^(d−k) ≤ 1

from k=0,d. See [FanBudgetSplit](FormalResearch/Discrete/FanBudgetSplit.lean)
and [FanStarPlan](FormalResearch/Discrete/FanStarPlan.lean).

### A single redraw, not independent perturbations

On the low row draw independently from β conditioned on F.
Let ν be β conditioned on H minus F (set difference) and

    γ = (β restricted to H − (c−p) ν) / p.

This is a probability law. On the high row draw independently
from γ, then with probability u replace **one** uniformly chosen
active coordinate by a fresh ν draw. At each letter both γ and
γ+(u/d)(ν−γ) are bounded by β/p. For a general pin, replacing
negative corrections by zero and expanding a product proves the
corresponding k-letter bound. If the low row can match the pin,
ν cannot match any fixed value. The high bound then improves by
the factor 1−k u/d. This is precisely the discount needed for
the chord inequality. The pins including a row use the separate
bounds A≤a/p and y≤(1−a)/p. See
[FanSlotProduct](FormalResearch/Discrete/FanSlotProduct.lean),
[FanMandatoryCap](FormalResearch/Discrete/FanMandatoryCap.lean),
[FanSplitLaw](FormalResearch/Discrete/FanSplitLaw.lean) and
[FanTwoOffer](FormalResearch/Discrete/FanTwoOffer.lean).

### Combining rows and checking support

All guarantees before normalization are linear in the earlier
weights and offer matrix. Split the rows at p. The total weighted
excess above p equals the shortfall below p. Couple these two
measures by their product divided by their common mass, then
divide by the individual deviations to recover the earlier weights.
Rows exactly at p can be sampled separately. This proves an
offer for every input, including zero weights and zero total
deviation. Normalize only once, then restore inactive sites from
the product prior. See [FanPrepaid](FormalResearch/Discrete/FanPrepaid.lean),
[FanCrossRows](FormalResearch/Discrete/FanCrossRows.lean),
[FanAllRows](FormalResearch/Discrete/FanAllRows.lean) and
[FanPrepaidLaw](FormalResearch/Discrete/FanPrepaidLaw.lean).

### Checks and recovery

Rerun the root commands and `python3 -B scripts/check_exact.py`.
This separate rational enumeration constructs full joint tables
and checks 100,126 nonzero cylinders across 1,383 instances,
including 250 non-nested pair branches and 496 partial redraws.
Binary tests exercise both strict cover types. All twelve earlier
scripts passed. Local build: 2,406 jobs, 910 named checks within
the three-axiom allowlist, imports, prohibited-token scan and fresh
replay passed. Combined build with e8dddf5: 2,856 jobs, 1,171
named checks.

## Pointwise path budgets XII: arbitrary disjoint stars

This extends ad79c090a0b10af5c2f6b65d00c3299b502f5f89. Let D be
any finite bipartite pattern in which each later site has at most
one distinct earlier parent. Write dᵢ for the number of distinct
later neighbors of earlier site i. Degrees may vary; isolates and
duplicate edges are harmless. The target relation and the two
reference laws must be the same across the entire forest. No
independence is required of a competing sampler.

### Exact minimum at prescribed density

For 0<p<1 put a=(p−p q)/(1−p q), and, when d≥2,

    F_d(p,q) = min(1, a/p + min(1,(1−a)/p) q^d).

For d=0,1 set F_d=1. The sharp factor is

    1/C_p(D) = min_{0≤q≤1} ∏ᵢ F_{dᵢ}(p,q).

[FanForestExact](FormalResearch/Discrete/FanForestExact.lean)
`forest_exact` gives attainment by one binary OR instance at fixed
density. Its `forest_test_iff` says testing only binary OR suffices.
[FanForestOR](FormalResearch/Discrete/FanForestOR.lean)
`forest_binary_iff` also proves that **at every q** the binary
OR instance with prior true weights a and p q has exactly the
displayed product as its inverse price. In particular the
truncation at 1 matters before forming products.

### The same parameter in every factor

For an arbitrary relation write b(v) for the later mass accepted
by earlier letter v, and α for the earlier prior. The key is one
new distribution, independent of the number of leaves:

    π(v) = α(v) (1−b(v))/(1−p),       q(v)=min(1,b(v)/p).

Under the input priors this is the earlier law conditioned on a
rejection. A d-leaf component can retain at least
E_π F_d(p,q(v)). To see this, return to a balanced pair of
rows from XI, now writing u for the high weight, c for its
degree and b for the low degree. The proposed lower bound on
the pair is

    r + t F_d(p,b/p),
    r=u(1−c)/(1−p),          t=(1−u)(1−b)/(1−p).

Here r+t=1 and r+t a=u. The right side consequently lies below
both affine covers at weight u as well as below 1. This is the
chord from the universal-high test at a to unit retention at
weight one. It works for all intermediate pins by the same
one-redraw construction as XI. A linear row-dependent target in
the offer cone makes this estimate survive the decomposition into
pairs. The original constant-target results in XI are retained
as specializations. See [FanRejectionChord](FormalResearch/Discrete/FanRejectionChord.lean),
[FanRejectionPair](FormalResearch/Discrete/FanRejectionPair.lean)
and [FanCommonScore](FormalResearch/Discrete/FanCommonScore.lean).

Multiply the single-component guarantees. Jensen for log under
the **same** π bounds the product of means below by the minimum
of the product. For the reverse inequality reserve arbitrary pins
outside each component, then apply the two binary covers inside
it. The prior factors over the disjoint scopes; the sampler need
not. See [FanCommonLog](FormalResearch/Discrete/FanCommonLog.lean),
[FanForestBuild](FormalResearch/Discrete/FanForestBuild.lean),
[FanSeparatePin](FormalResearch/Discrete/FanSeparatePin.lean)
and [FanForestBound](FormalResearch/Discrete/FanForestBound.lean).

### Letting the density vary

For d≥2 put B_d(q)=1−q+q^d, otherwise B_d=1. Then

    Universal(D,C)  iff  1 ≤ C ∏ᵢ B_{dᵢ}(q)  for every 0≤q≤1.

In particular the best universal C is the reciprocal of one
polynomial minimum. Indeed B_d≤F_d at all p, and at p→0 the
upper bound (1−q)/(1−p q)+q^d tends to B_d for d≥2. The
density-one case has unit cost. See [FanForestSparse](FormalResearch/Discrete/FanForestSparse.lean)
and [FanForestUniversal](FormalResearch/Discrete/FanForestUniversal.lean)
`forest_uniform_iff`, `forest_uniform_exact`. The polynomial
minimum is attained; the limiting density zero is not itself an
admissible test.

There is a **strict saving** over multiplying the individual
universal prices if and only if at least two distinct degrees
≥2 occur. The individual minimizers d^(−1/(d−1)) are unique
and strictly increasing. See [FanDegreeCorners](FormalResearch/Discrete/FanDegreeCorners.lean)
and [FanDegreeGap](FormalResearch/Discrete/FanDegreeGap.lean)
`forest_saving_iff`. This is a distinction between joint and
separate worst inputs, not a benefit from correlating samplers.

### Checks and recovery

Rerun the root commands and `python3 -B scripts/check_forest.py`.
This separate rational test directly enumerates 56,306 joint
cylinders and 64 covering terms on forests with degrees 0 to 3.
It also checks numerical premises for an illustrative separation:
one degree-2 and one degree-d≥64 component save a factor >6/5
over the separate product. For q≤9/10 the large factor is ≥1/10,
while its minimum is at most 1/16+(15/16)^64. For q≥9/10 the
quadratic is at least 91/100 versus its minimum 3/4. The example
is a separate calculation; the qualitative iff above is formal.
All thirteen earlier scripts passed. Local build: 2,422 jobs,
987 named checks within the three-axiom allowlist, imports,
prohibited-token scan and fresh replay passed. Combined build
with e8dddf5: 2,872 jobs, 1,248 named checks.

## Pointwise path budgets XIII: the earlier law is prescribed

Continuation of 8e8a490debdb4bd3c08d99fc7df7c6cebfa00c76.
Keep the forest D of XII and 0<p<1. Fix the earlier law α on
a finite alphabet V with at least two elements. The later law β
on V and the relation are adversarial, subject to density p.
Define q(a)=(p−a)/(p(1−a)) for 0≤a<p. Then

    1/C_{p,α}(D) = min_{S⊆V : α(S)<p} ∏ᵢ F_{dᵢ}(p,q(α(S))).

[FanPrescribedExact](FormalResearch/Discrete/FanPrescribedExact.lean)
`fixed_earlier_exact` gives the finite optimum and one attaining
relation, with α unchanged and β supported on at most two letters:
accept when the earlier letter belongs to S or the later letter
is the marked one. [FanCoarsen](FormalResearch/Discrete/FanCoarsen.lean)
shows that projecting a competitor to these two flags preserves
all cylinder guarantees; [FanSubsetOR](FormalResearch/Discrete/FanSubsetOR.lean)
then uses XII's exact binary lower bound. Restricting XII's
minimum to subset masses is not automatic: the decomposition
into pairs there can split the mass of one atom.

### A simultaneous cutoff and the constructive upper bound

Write bᵢ for the later mass accepted by earlier letter i. On
**every** instance, the subset {i : bᵢ≥p} works for all leaf
counts simultaneously, with no atom split in the choice of the
subset. If its mass a is at least p, its rows suffice for unit
cost, and one can use the empty subset in the formula. Otherwise
put qᵢ=bᵢ/p and consider a star with d≥2 leaves.

* Assign a high row j mass αⱼ/p. Start a low row i with mass
  r αᵢ qᵢ^d/p, using independent conditional letters. Write
  L=1−a, M=∑low αᵢ qᵢ^d and x=∑high αⱼ(qⱼ−1).
* The redraw probability on row j is
  τⱼ=(qⱼ−1) min(d,p/(1−p)). Put z=∑high αⱼ τⱼ and
  B=min(L,p−a+z). Begin with r=B/L; decrease r only if needed
  to obtain a+rM≤p, then with equality. This retains at least
  F_d(p,q(a)). Indeed M≥L Q^d, Q=1−x/L≥q(a), by the tangent
  inequality. If B=L this is enough. Otherwise, when d x B≤zL,
  Bernoulli gives B Q^d≥p−a. In the remaining case necessarily
  x=(1−p)z/p and d(1−p)B≥pL; a tangent at q(a) gives
  B(Q^d−q(a)^d)≥(a−z)q(a)^d, so B Q^d≥p q(a)^d.
  See [FanPremium](FormalResearch/Discrete/FanPremium.lean)
  and [FanPremiumPlan](FormalResearch/Discrete/FanPremiumPlan.lean).
* Each high row chooses a low row with probability
  θᵢ=αᵢ(1−qᵢ^d)/(L−M). Its single redraw, when made, is on
  a letter outside that low row. For k pinned leaves let λ
  be the total θ-mass of low rows that accept every pin.
  In units of the prior divided by p, the high charges are at
  most a−λ(k/d)z. The low charges are at most
  rM+(p−a−rM)+λ(k/d)z by the chord bound on qᵢ^(d−k).
  Thus the shared budget is satisfied. The individual mixed
  bounds are checked separately, including zero degrees.
  See [FanHighBatch](FormalResearch/Discrete/FanHighBatch.lean),
  [FanLowBatch](FormalResearch/Discrete/FanLowBatch.lean)
  and [FanPrescribedBatch](FormalResearch/Discrete/FanPrescribedBatch.lean).
* [FanPrescribedForest](FormalResearch/Discrete/FanPrescribedForest.lean)
  combines the resulting samplers. The earlier `forest_paste`
  is now a specialization of the same gluing lemma.

### A two-leaf test of exact bisection

At p=3/5 and d=2 the inverse price is at least 25/27. The
two terms in the OR minimum, after subtracting 25/27 and
multiplying by 1−3q/5, are

    ((1−q)(9q−3)^2+3q+1)/135,      2(3q−1)^2/27.

Only the second can vanish, exactly at q=1/3, hence at a=1/2.
[FanPartition](FormalResearch/Discrete/FanPartition.lean)
`partition_fork` proves that the least cap is 27/25 **iff**
some subset has α-mass 1/2. For normalized positive integer
weights this is the exact bisection decision, not an approximation
statement. No complexity-class formalization is claimed.

### Checks and recovery

Rerun the root commands and `python3 -B scripts/check_prescribed.py`.
This separate rational test constructs full offers on all 512
relations on three letters at three pairs of priors (skipping
density zero and one) for two leaves, and samples the same grid
for three leaves. It verified 97,456 cylinders up to permutation
of the leaves and 1,330 bisection tests. All fourteen earlier
scripts passed. Local build: 2,440 jobs, 1,036 named checks in
the three-axiom allowlist, imports, prohibited-token scan and
fresh replay passed. Combined build with e8dddf5: 2,890 jobs
and 1,297 named checks.

## Pointwise path budgets XIV: the individual star, not just its worst case

Continuation of 4d2896bbcec304f6e3ae33df7faeef26e560b35c.
Fix a d-leaf star, d≥2, center earlier. Let α and β be the
earlier and later laws, bᵢ the β-mass of the neighbors of earlier
letter i and 0<p=∑αᵢ bᵢ<1. Set v=(1−p)/p. Write H for
the reciprocal of the best cap on this **particular** instance.
Then the formula

    H = min(1, (1/p) ∑ᵢ αᵢ min(1,(bᵢ/p)^d))

holds on **every** finite instance at density p if and only if

    v<1  and  (1+v)(1−v²)^(d−1) ≥ 1.

[FanClippedSwitch](FormalResearch/Discrete/FanClippedSwitch.lean)
`exact_by_rows_iff` proves both directions, including equality
at the switch. In particular for d=2 the criterion is p²≥1−p,
i.e. p≥(√5−1)/2. A binary OR violates the displayed formula
at every density outside the regime. The negative direction here
concerns this specific formula, not all conceivable degree tests.

### Why the mixed cover can become exact

The empty pin gives 1. On each row one can instead pay for the
center or for the full valid word, whichever is cheaper. This
gives the other upper bound on H at all densities. See
[FanStarGeometry](FormalResearch/Discrete/FanStarGeometry.lean)
and [FanClippedExact](FormalResearch/Discrete/FanClippedExact.lean)
`clipped_necessary` and `clipped_exact`.

Use the sampler of XIII **before** its last Jensen relaxation.
When a≥p, high rows suffice; otherwise B=min(L,p−a+z)
and it retains min(1,(a+B M/L)/p). If B=L we are done. If
B=p−a+z≤L, it is enough to show B Q^d≥B−z, with Q=1−x/L.
When z=d x this follows by Bernoulli. Otherwise x=v z. Write
t=z/L. We have B≤pL(1+t) by z≤a.

* For t≤v, log concavity and the switch condition give
  (1+t)(1−v t)^(d−1)≥1. Consequently
  pL(1+t)(1−Q^d)≤z.
* For t≥v, the switch condition gives (1−v²)^d≥1−v.
  The supporting line of (1−v t)^d at t=v has slope at
  least −1 by comparison with the secant to t=0. Thus
  Q^d≥1−t and L(1−Q^d)≤z.

In either case the proposed law can retain one whole unit.
See [FanPriceThreshold](FormalResearch/Discrete/FanPriceThreshold.lean),
[FanPaymentThreshold](FormalResearch/Discrete/FanPaymentThreshold.lean),
[FanClippedMass](FormalResearch/Discrete/FanClippedMass.lean).
Conversely, below the switch choose q just to the right of
max(0,1−v²). Then q^(d−1)(1−p q)<1−p and 1−p q<v.
The later-only binary cover strictly beats both 1 and the mixed
formula; see [FanLaterSwitch](FormalResearch/Discrete/FanLaterSwitch.lean).

### Sharp constant, rigidity and stability

In this entire regime let u be the unique root in (0,1) of

    d u^(d−1) − (d−1)p u^d = p,
    g = (d−1) v u^d.

The right side of the equation is p, not 1 as for the earlier
clipping estimate. The worst inverse cap is 1−g. An instance
is worst exactly when every positive earlier row has degree 1
or p u. There is no restriction on overlaps of the low rows.
With **both measures fixed**, a worst relation exists exactly
when α has a subset of mass (p−p u)/(1−p u) and β has a
subset of mass p u. If not, one strict improvement holds
simultaneously for all relations at that density.

More quantitatively let πᵢ=αᵢ(1−bᵢ)/(1−p). Every instance
admits a law retaining at least

    1−g + g E_π[(min(1,bᵢ/p)−u)^2].

Indeed the mixed branch M(q) satisfies

    (M(q)−(1−g))(1−p q) = v (q^d−u^d−d u^(d−1)(q−u)).

The tangent remainder is at least (d−1)u^(d−2)(q−u)^2.
Clipping to one preserves the weaker gap g(q−u)^2. Apply
the rejection law from XII. Conversely at the two possible
degrees the mixed cover is tight. See [FanMixedContact](FormalResearch/Discrete/FanMixedContact.lean),
[FanStarVariance](FormalResearch/Discrete/FanStarVariance.lean),
[FanStarRigidity](FormalResearch/Discrete/FanStarRigidity.lean)
and [FanThresholdRigidity](FormalResearch/Discrete/FanThresholdRigidity.lean)
`threshold_rigidity`.

The fork p=3/5,d=2 already lies **outside** the universal
mixed-price regime. Yet the same extremal classification still
holds there, with u=1/3 and gap coefficient 1/135 instead of g.
[FanBothExact](FormalResearch/Discrete/FanBothExact.lean)
`fork_equality` and `fork_both` give the individual iff (row
masses 1 or 1/5), and the fixed-priors iff (subset masses
1/2 and 1/5). This distinguishes a worst-case formula from a
formula for every instance.

### Checks and recovery

Rerun the root commands and `python3 -B scripts/check_switch.py`.
The standard-library portion checked 22,018 endpoint interpolations
and 1,564 strict binary obstructions with exact fractions. With
`--lp` and SciPy installed, 1,360 additional numerical LPs used
one variable per supported word and all subsets of coordinates
as pins, without symmetry reduction. All 316 comparisons in the
exact regime agreed within 1e−7. There were 25 strict gaps from
the formula outside it and six fork equality cases. These LPs
are cross-checks, not inputs to the proofs. All fifteen previous
scripts passed. Local build: 2,455 jobs, 1,089 named checks
in the three-axiom allowlist, imports, prohibited-token scan
and fresh replay passed. Combined build with e8dddf5: 2,905 jobs
and 1,350 named checks.

## Pointwise path budgets XV: exactly when the rows determine the price

Continuation of 5c84ef6897b94bd30d7789eb5023865b6dcccab9.
Fix any finite forest of disjoint stars with centers earlier, with
largest branching degree d≥2. Fix 0<p<1. The following are equivalent:

* For every pair of finite priors, any two relations at density p
  with the **same ordered vector** of earlier row masses admit
  precisely the same caps.
* p≥p_d, where p_d=1/(1+v_d) and v_d is the unique root in (0,1)
  of (1+v)(1−v²)^(d−1)=1.

The threshold is included. It satisfies

    (d−1)/d < p_d < d/(d+1).

Thus p_d is strictly increasing, d(1−p_d)→1, and p₂=(√5−1)/2.
This upgrades XIV from a test for a specific formula to an iff
for **any** degree-only rule. With no branching, the unit cap
always suffices. This concerns atomic path budgets, not the
entropy inequality used to answer Problem 6.3.

[FanShapeDegree](FormalResearch/Discrete/FanShapeDegree.lean)
`forest_density_switch` and [FanForestShape](FormalResearch/Discrete/FanForestShape.lean)
`forest_determined_iff` give the criterion. In
[FanShapeRoot](FormalResearch/Discrete/FanShapeRoot.lean) and
[FanShapeThreshold](FormalResearch/Discrete/FanShapeThreshold.lean),
interpolation from a point at height at least one gives strict
inequality at every smaller positive argument. Bernoulli gives
strict excess at v=1/d; multiplying by (1+v²)^(d−1) shows
(d−1)v<1 whenever 0<v<1 and the profile is at least one.

### Exact tensorization on each individual instance

At every density 0<p<1, with the relation and priors fixed,
each component minimum exists and the forest minimum equals
their **product**, even when allowing arbitrary dependence
between components. In particular at p≥p_d the product runs
over the reciprocals in XIV for all branching degrees; isolated
sites, single edges and parallel copies need no extra charge.

* [FanCapCompact](FormalResearch/Discrete/FanCapCompact.lean)
  intersects the closed linear constraints for the law and cap
  with a compact box using any feasible cap as upper bound.
* [FanBranchRestrict](FormalResearch/Discrete/FanBranchRestrict.lean)
  restores the reference law outside one component. For a pin
  T away from that component, write X=p^cost(T) μ(T).
  When X>0 the conditional law given T meets the local constraints
  at cap C·prior(T)/X, by testing all unions with local pins.
  Hence X≤C·prior(T)/Cᵢ where Cᵢ is the local optimum. This
  also holds at X=0. See
  [FanBranchConditional](FormalResearch/Discrete/FanBranchConditional.lean).
* Divide one component at a time; the empty pin gives the lower
  bound. Product laws attain it. See
  [FanTensor](FormalResearch/Discrete/FanTensor.lean) and
  [FanTensorValue](FormalResearch/Discrete/FanTensorValue.lean)
  `instance_tensor`, `forest_by_rows`.

### A matched pair on four letters below the switch

Choose 0<q<1 so that, with b=pq and a=(p−b)/(1−b), we have
1−a>p and a+p q^d<p. This uses the strict obstruction of XIV.
Give earlier letters 0,1,2,3 masses a,p/2,(1−a)/2,(1−a−p)/2
and later letters masses b²,b(1−b),b(1−b),(1−b)². All are
strictly positive. Row 0 accepts all letters. In the aligned
case all other rows accept A={0,1}. In the crossed case only
row 2 changes, to B={0,2}. Every row keeps its mass.

The aligned instance projects to binary OR, forcing a d-star
retention of at most a/p+q^d. For the crossed instance first
put mass a/p on row 0 using a uniformly chosen one of A or B
and forcing one randomly chosen leaf outside it. Give rows
1 and 2 each q^d/2 using conditional iid draws on A and B.
If a fraction λ of A and B is compatible with a k-leaf pin,
its scaled later-only cost is bounded by

    a(1−λ k/d) + λ p q^(d−k) ≤ p.

This is the chord bound between k=0,d. A nonempty pin to all
ones has λ≤1/2, so the inequality has slack at least (p−a)/2.
The empty pin also has slack. Thus row 3 can receive a positive
extra mass on the all-ones word without violating even partial
pins. See [FanShapePlan](FormalResearch/Discrete/FanShapePlan.lean)
through [FanShapeSwitch](FormalResearch/Discrete/FanShapeSwitch.lean)
`same_rows_gap`, `fork_shape_switch`.

At every other component the crossed law can still meet the
binary OR benchmark since every nonuniversal row has degree b.
The strict saving therefore survives the full product. See
[FanTensorGap](FormalResearch/Discrete/FanTensorGap.lean) and
`forest_same_rows_gap`. No crossing example asserts optimality
of its improving law or minimality of the alphabet size.

### Checks and recovery

Rerun the root commands and `python3 -B scripts/check_shape.py`.
Exact fraction checks enumerated 39,000 pins in eight matched
examples at d=2,…,5. With SciPy and `--lp`, 126 independent
numerical optimizations checked all 42 comparisons of a joint
two-star LP against separate component LPs within 1e−7 (12
nonunit). These calculations are not proof inputs. The prior
sixteen scripts passed. Local build: 2,474 jobs, 1,141 named
checks under the three-axiom allowlist, imports, prohibited-token
scan and fresh replay. Combined with e8dddf5: 2,924 jobs and
1,402 named checks.

## Pointwise path budgets XVI: the margin-only approximation dichotomy

Continuation of e5ca7cc5403138d599b8e63804e2b21f212f42c6.
Fix any d≥2 and feasible density 0<p<1 for finite uniform matrices
(equivalently, rational p). Suppose two square zero-one matrices on
the same alphabet have density p and identical **indexed row and
column counts**. How far apart can the prices on t disjoint d-stars
be, allowing any joint sampler?

* If p≥p_d of XV, the prices agree for every t.
* If p<p_d, there are two **fixed** such matrices and constants
  1≤A<B for which one admits cap A^t while the other requires at
  least B^t for every t. Neither matrix size nor density changes.

Thus even a finite comparison factor depending on d,p alone is
possible iff factor one works. See
[FanMarginDichotomy](FormalResearch/Discrete/FanMarginDichotomy.lean)
`finite_margin_factor_iff`,
[FanMarginSeparation](FormalResearch/Discrete/FanMarginSeparation.lean)
`uniform_separation` and
[FanMarginPower](FormalResearch/Discrete/FanMarginPower.lean).
Here `starCopies t d` has the centers and leaves in the common
index type; the unused sites in the opposite parts are harmless.

For a **single** nonempty forest with maximum branching degree d,
the same switch characterizes when the margins determine the price.
This holds for all real 0<p<1 with arbitrary priors (even strictly
positive priors on six letters suffice for failure), and for all
rational 0<p<1 with uniform priors. See
[FanMarginSwitch](FormalResearch/Discrete/FanMarginSwitch.lean)
`margin_density_switch` and
[FanMarginUniform](FormalResearch/Discrete/FanMarginUniform.lean)
`uniform_margin_density_switch`. These are pointwise sampler
results, not additional restrictions on the entropy bound.

### Changing four entries

Take q,a,b as in XV: b=pq, a=(p−b)/(1−b), 1−a>p and
J=a/p+q^d<1. Choose small positive τ,u with 2τ<1−a−p,
2u<min(b,1−b). Write v=(1−a−p−2τ)/2. Give the earlier
and later alphabets masses

    earlier:  a, p, τ, τ, v, v
    later:    b−2u, u, u, u, u, 1−b−2u.

Row 0 accepts everything, rows 1,4,5 accept A={0,1,2}.
Rows 2,3 in the block matrix accept {0,3,4} and A;
in the spread matrix they accept {0,3,2} and {0,1,4}.
Every nonuniversal row has mass b and every column keeps
its mass. See [FanMarginDegree](FormalResearch/Discrete/FanMarginDegree.lean).

Bound the block retention (inverse price) from above by
covering row 0, the leaf words A^d, and row 2 words not in A^d.
For the spread retention use a feasible law from below:

    block  ≤ J + (τ/p) (q^d−((b−2u)/p)^d)
    spread ≥ J + (2τ/p) (q^d−((b−u)/p)^d).

These are strictly separated by strict convexity. See
[FanMarginAligned](FormalResearch/Discrete/FanMarginAligned.lean)
`aligned_offer` and
[FanMarginSpread](FormalResearch/Discrete/FanMarginSpread.lean)
`offer_gap`, `spread_prepaid`.

For the lower certificate allocate a/p to row 0 with one
mandatory redraw outside A, and q^d to row 1 conditional iid
on A. Give each exceptional row its full mixed-pin mass on
words outside A^d. Pins containing a letter outside A cost
at most (a+2τ)/p; complete leaf pins in A get no exceptional
contribution. For k<d pinned leaves in A the scaled slack is

    p−a(1−k/d)−p q^(d−k) ≥ (p−a−p q^d)/d.

Choose 2τd≤p−a−p q^d. This handles all partial pins; see
[FanMarginEscape](FormalResearch/Discrete/FanMarginEscape.lean)
through [FanMarginCharge](FormalResearch/Discrete/FanMarginCharge.lean).
For a forest choose one τ small enough for all branching degrees
where J<1. The other components already have a unit guarantee
for the spread matrix. Tensorization gives the gap, including
against arbitrary couplings. See
[FanMarginComponents](FormalResearch/Discrete/FanMarginComponents.lean)
and [FanMarginForest](FormalResearch/Discrete/FanMarginForest.lean).

### Removing the weights without changing any cap

At any positive density, for **any arity and pattern**, splitting
letters into fibers and pulling back the relation preserves all
feasible caps:
[FanCloneInvariant](FormalResearch/Discrete/FanCloneInvariant.lean)
`clone_iff`. Push a fine sampler down; in the opposite direction
sample each fine letter independently within its prescribed fiber
according to the conditional prior. The full pin bound rules out
positive sampler atoms over null prior atoms. See
[FanClonePin](FormalResearch/Discrete/FanClonePin.lean).
Choose rational parameters by strictness and continuity at
rational p, then clear the denominators on one common alphabet
for both priors. This realizes p exactly; see
[FanMarginRational](FormalResearch/Discrete/FanMarginRational.lean)
and [FanClonePair](FormalResearch/Discrete/FanClonePair.lean).

### Checks and recovery

Rerun the root commands and `python3 -B scripts/check_margins.py`.
Independent exact-fraction controls (not Lean inputs) included
two uniform pairs with **exact** prices:

* 6×6, d=3, p=4/9: 512/489 versus 1.
* 8×8, d=2, p=7/16: 343/340 versus 1.

Use respectively one or two universal rows, then copies of {0,1},
and two final rows {0,1},{2,3} or {0,2},{1,3}. The script checks
primal certificates against every cylinder and a matching cover:
6,260 pins here and 58,653 more on nine perturbations. No claim
of minimal alphabet or sharpness of the general perturbation
bounds. All prior seventeen scripts passed. Local build: 2,500
jobs, 1,210 named three-axiom checks, imports, prohibited-token
scan and fresh replay. Combined with e8dddf5: 2,950 jobs and
1,471 named checks.

## Pointwise path budgets XVII: one switch can flip the unit decision

Continuation of 094d9b63b121061db8ecf4f1a72813655b06a063.
Fix a disjoint star forest with largest degree d≥2 and rational
0<p<1. The threshold p_d from XV is sharp even for this question:

> Can switching the two diagonals of just **one** two-by-two
> submatrix turn a unit-cost instance into a nonunit instance?

At or above p_d, no. Below p_d, yes, for every multiple of some
base size N=N(d,p). These are uniform square zero-one matrices at
exactly p. Every row and column has a positive sum and only four
entries change; all indexed margins agree. See
[FanFlipUniform](FormalResearch/Discrete/FanFlipUniform.lean)
`pivotal_forest`, `switch_stable_iff`, and
[FanFlipAmplification](FormalResearch/Discrete/FanFlipAmplification.lean)
`unit_switch_threshold`, `pivotal_amplification`. In particular
on t disjoint d-stars the same two matrices at a given size
have exact prices 1 and B^t for every t, with B>1 possibly
depending on that size. The price is a pointwise sampler cap,
not a homomorphism density.

### Tuning the empty pin exactly

[FanFlipWindow](FormalResearch/Discrete/FanFlipWindow.lean)
chooses rational 0<q<1 so that

    p < q^(d−1),       q^(d−1)(1−pq) < 1−p.

Indeed, at the obstruction of XV the second inequality holds
and p(1−pq)<1−p. If necessary increase q until q^(d−1)=p;
the second inequality still holds there. Now perturb to the right.
With b=pq and a*=p(1−q^d), these inequalities say

    a*+pb < p < a*+(1−a*)b.

Use the same low rows 1,2,3,4 and later prior as in XVI.
Row 5 now accepts only letter 1 (mass u). Choose u and then τ
small, both strictly positive, and set

    a = a*−2τ(q^d−((b−u)/p)^d),
    w = (a+(1−a)b−p)/(b−u),
    earlier masses: a, p, τ, τ, 1−a−p−2τ−w, w.

Both filler masses are positive by the two strict inequalities
above. This makes the density exactly p and the spread retention
certificate exactly 1. The block upper certificate is still
strictly smaller, since row 5 is covered by the same common word.
See [FanFlipRows](FormalResearch/Discrete/FanFlipRows.lean) and
[FanFlipCover](FormalResearch/Discrete/FanFlipCover.lean).

The previous partial-pin slack estimate vanishes at the endpoint.
Instead, for 0<k<d the strict power chord gives

    a*(1−k/d)+p q^(d−k) < p

even with a replaced by a*. Reserve 2τ within all these finitely
many slacks. The tests at the two ends are separate: k=0 costs
exactly p in this scaling, while at k=d every common pin receives
only the ordinary row. See
[FanFlipChord](FormalResearch/Discrete/FanFlipChord.lean),
[FanFlipParameters](FormalResearch/Discrete/FanFlipParameters.lean)
and [FanFlipUnit](FormalResearch/Discrete/FanFlipUnit.lean).
The six-letter weighted unit change works at **all real**
0<p<p_d under strictly positive priors:
[FanFlipWeighted](FormalResearch/Discrete/FanFlipWeighted.lean).

### Why a four-cell change survives cloning

Cloning preserves the unit decision at both endpoints, but
usually changes many cells. Pair the equally numerous clones
of rows 2,3 and of columns 4,2. Perform a separate elementary
switch for every pair of pairs. These blocks are disjoint.
At least one step changes the unit decision; no monotonicity of
intermediate prices is assumed. To realize every multiple, repeat
the uniform alphabet **before** locating that step, not afterwards.
See [FanFlipFibers](FormalResearch/Discrete/FanFlipFibers.lean)
through [FanFlipPivot](FormalResearch/Discrete/FanFlipPivot.lean),
[FanFlipLift](FormalResearch/Discrete/FanFlipLift.lean) and
[FanFlipSize](FormalResearch/Discrete/FanFlipSize.lean).

On any fixed relation and priors, deleting leaves preserves every
feasible cap. Map the active coordinates injectively and refill
all isolates independently. Hence unit cost on a forest is
equivalent to unit cost on just one largest star. This also handles
different ambient index types and repeated edges. See
[FanStarMonotone](FormalResearch/Discrete/FanStarMonotone.lean),
[FanStarCopies](FormalResearch/Discrete/FanStarCopies.lean) and
[FanStarUnit](FormalResearch/Discrete/FanStarUnit.lean)
`forest_unit_at`.

### Checks and recovery

Rerun the root commands and `python3 -B scripts/check_flip.py`.
Exact fraction checks covered 78,204 pins of twelve unit pairs,
including the fork at p=61803/100000. Optional `--lp` used SciPy
to solve 24 numerical LPs along five paths from XVI's small
uniform examples and their clones. In the 12-letter d=3 example,
the first two switches took retention from about 0.95508 to
0.99957 and then to 1 (tolerance 1e−7). No numerical output
is a proof input. The prior eighteen scripts passed. Local build:
2,522 jobs, 1,260 named checks under the three-axiom allowlist,
imports, prohibited-token scan and fresh replay. Combined with
e8dddf5: 2,972 jobs and 1,521 named checks.

## Pointwise path budgets XVIII: the quadratic sensitivity scale

Continuation of 77e9fe2d0b1fbd432c3e64c55983241fe6eb679c.
Fix d≥2, rational 0<p<1, an n×n zero-one matrix of density p,
and t disjoint copies of a d-leaf star. Write C(R) for its
optimal price at uniform priors. An elementary switch exchanges
the two diagonals of a two-by-two submatrix with precisely two
opposite ones. How far can C move in at most k such switches?

* At or above p_d (XV), the ratio is always 1.
* Below p_d, for **every sufficiently large feasible n** (pn²
  integral) and every 1≤k≤n²,

      max log(C(R)/C(S)) = Θ_{d,p}(t k / n²).

  One pair per n,k realizes the lower estimate for all t. Both
  matrices have positive sums on every row and column, the same
  indexed margins, and for k=1 a genuine single switch.

See [FanSwitchScale](FormalResearch/Discrete/FanSwitchScale.lean)
`switch_lower`, `switch_exact` and
[FanSwitchRatio](FormalResearch/Discrete/FanSwitchRatio.lean)
`switch_upper`. These bounds do not assert either a sharp leading
constant or that the lower pair straddles the unit threshold.
XVII handles that decision separately.

### A Lipschitz bound in any arity

For a finite pattern A, product prior μ and a relation R write H(R)
for the supremum of feasible retained masses (reciprocals of
positive caps, with zero adjoined). If R and S have equal density
p>0, then

    |H(R)−H(S)| ≤ μ(R∖S) Σ_{e∈A} p^(−a_e),

where a_e is the path price of pinning exactly one transversal,
the vertices of e. Parallel edges count as supplied. Condition a
feasible law for R on still satisfying S. Every discarded assignment
of positive weight lost an edge. On each edge the transversal pin
caps control the total loss, by the exact prior marginal. Take
suprema and reverse, noting μ(R∖S)=μ(S∖R). See
[FanSensitivityGeneral](FormalResearch/Discrete/FanSensitivityGeneral.lean)
`edit_distance` and its imports. No LP duality or optimizer
existence is needed for this estimate.

For one star all a_e=2 and H≥1/L_d, so log C=−log H changes by
at most d L_d μ(R∖S)/p². Each switch deletes two cells. Summing
even along paths with overlapping changes, then tensorizing,
gives the explicit upper bound 2 d L_d t k/(pn)². See
[FanSensitivityLog](FormalResearch/Discrete/FanSensitivityLog.lean)
and [FanSwitchBudget](FormalResearch/Discrete/FanSwitchBudget.lean).

### From a fixed gap to every feasible size

Take the unit-changing pair from XVII, cloned to size N, with
fixed positive log gap L. Repeat every letter to get any multiple
m of N. The endpoints have the same prices as before. The disjoint
switch path between them has length at most m². Even a score F
differing from log C by at most L/4 throughout the density slice
has endpoint gap at least L/2. For n≥m partition the path into
at most 2n²/k chunks of length at most k. Some chunk must drop by
at least L k/(4n²), without any monotonicity assumption. See
[FanSwitchChunks](FormalResearch/Discrete/FanSwitchChunks.lean)
through [FanSwitchRobust](FormalResearch/Discrete/FanSwitchRobust.lean).

Now take m=N⌊n/N⌋. Use the same frame outside the core on all
matrices, occupying exactly p(n²−m²) cells, including all n−m
new diagonal cells. This is possible once pn≥1. Couple a uniform
new letter to a uniform old one by keeping core letters and
resampling outside ones. The old and framed relations, pulled
back to this product coupling, disagree with probability at most
2(n−m)/n. By cloning invariance and the Lipschitz bound, the
framed log price differs from the original by at most
2 d L_d (n−m)/(n p²), less than L/4 eventually. Use this score
F **before** locating a chunk: an additive padding error of
order 1/n would swamp the desired single-switch gain if applied
afterward. Padding preserves every elementary move. See
[FanPadFrame](FormalResearch/Discrete/FanPadFrame.lean),
[FanPadCoupling](FormalResearch/Discrete/FanPadCoupling.lean),
[FanPadTransfer](FormalResearch/Discrete/FanPadTransfer.lean)
and [FanSwitchAllSizes](FormalResearch/Discrete/FanSwitchAllSizes.lean).

### Checks and recovery

Rerun the root commands and `python3 -B scripts/check_sensitivity.py`.
Exact checks covered 37,899 grouped signed walks and 1,235
padding and coupling cases. Optional `--lp` used SciPy for 234
ternary-constraint LPs (7,329 equal-density comparisons) plus
192 star LPs. None of the 94 random switched pairs showed a strict
difference; both structured controls did. No numerical output
is a proof input. The prior nineteen scripts passed.
Local build: 2,546 jobs, 1,321 named checks under the three-axiom
allowlist, imports, prohibited-token scan and fresh replay.
Combined with e8dddf5: 2,996 jobs and 1,582 named checks.

## Pointwise path budgets XIX: all differences of forest prices

Continuation of d8255f267b2f27132045c13ff178e1b38d8fd80d.
Fix a maximum degree D and a density 0<p<1. Call a degree
2≤j≤D active if p<p_j, with the exact cutoff from XV. Write
h_j(F) for the number of earlier vertices of F with j distinct
later neighbors. Let F,G be arbitrary disjoint star forests of
maximum degree ≤D, allowing isolates and repeated edges. Put

    B(R) = C_F(R)/C_G(R),
    M = Σ_{active j} |h_j(F)−h_j(G)|.

The forests need not live on the same vertex sets. Their
prices are evaluated at the same target relation and priors.

* At **every real density** p, the indexed row masses suffice
  to determine B on all finite instances iff M=0. When M>0, even
  both sets of indexed margins fail on six-letter examples
  with strictly positive priors.
  See [FanDegreeWeighted](FormalResearch/Discrete/FanDegreeWeighted.lean)
  `relative_rows_iff`, `relative_separation` and
  [FanDegreeDistance](FormalResearch/Discrete/FanDegreeDistance.lean)
  `degreeDistance_iff`.
* For rational p, on uniform n×n matrices with pn² integral, for
  every sufficiently large n and 1≤k≤n²,

      max |log B(R) − log B(S)| = Θ_{D,p}(M k / n²),

  the maximum over pairs at distance at most k elementary
  switches. It is zero when M=0. Constants and size threshold
  are uniform over **both forests**, including when component
  counts grow or nearly cancel. Lower witnesses have positive
  indexed margins and, for k=1 and M>0, use one actual switch.
  See [FanDegreeRatio](FormalResearch/Discrete/FanDegreeRatio.lean)
  `relative_switch_upper` and
  [FanDegreeLower](FormalResearch/Discrete/FanDegreeLower.lean)
  `relative_switch_lower`.

### Why arbitrary signed differences cannot cancel

The stronger statement is about real weights v_j of either sign,
not just integer differences. Define

    L_v(R) = Σ_{active j} v_j log C_j(R),

where C_j is the single-star price. The same quantitative theorem
holds with log B replaced by L_v and M by Σ|v_j|. The lower pair
can depend on v, n and k. See
[FanTriangularScale](FormalResearch/Discrete/FanTriangularScale.lean)
`score_lower` and
[FanTriangularRate](FormalResearch/Discrete/FanTriangularRate.lean)
`score_switch_upper`. The latter uses the sum of the edit rates
from XVIII. The reduction from forest ratios follows because
each component contributes its log price exactly, counts of
degrees zero and one are irrelevant, and inactive terms are
unchanged when row masses agree. See
[FanDegreeTax](FormalResearch/Discrete/FanDegreeTax.lean) and
[FanDegreeStable](FormalResearch/Discrete/FanDegreeStable.lean).

To test an active degree d, take XVII's two weighted endpoints
with the same six-letter predicates for every d, varying the
priors. Shrink τ a little further so that

    a ≥ p(1−q^(d−1)).

The full d-star has a positive log gap. Yet for every smaller
active j both endpoints have cost 1: take scaled masses
p(1−q^j) on the universal row and p q^j on the common row,
ignoring all exceptional letters. The power chord and mandatory
redraw pay every partial pin. See
[FanTriangularUnit](FormalResearch/Discrete/FanTriangularUnit.lean)
and [FanTriangularTest](FormalResearch/Discrete/FanTriangularTest.lean).
No sign or closed formula for the entries above the diagonal
is needed.

Pick the largest degree with v_j nonzero. Its test sees only
the diagonal contribution. Compactness of the coefficient unit
sphere makes the best absolute signal across these probes
bounded away from zero uniformly. Clone each probe and pad
**before** choosing the signed switch chunk, as in XVIII. Only
finitely many base sizes occur; take a common size threshold,
then rescale v. See
[FanTriangularUniform](FormalResearch/Discrete/FanTriangularUniform.lean),
[FanTriangularLift](FormalResearch/Discrete/FanTriangularLift.lean)
and [FanTriangularCore](FormalResearch/Discrete/FanTriangularCore.lean).

### Exactly one fixed measurement per active degree

There is a stronger quantifier order. For fixed D,p as in the
rational result and every admissible large n,k, let h denote the
number of active degrees. One can choose **h pairs before seeing
the forests or weights**. Write r_i for the vector of their
single-star log-price changes, multiplied by n²/k. Then for all
real coefficient vectors v simultaneously,

    A ||v||₁ ≤ Σ_{i=1}^h |⟨v,r_i⟩| ≤ B ||v||₁,

with fixed A,B>0 depending only on D,p. See
[FanResponseBasis](FormalResearch/Discrete/FanResponseBasis.lean)
`switch_basis`. For k=1 these are literal single switches. Fewer
linear readings cannot give this estimate on real scores, by
[FanResponseMinimal](FormalResearch/Discrete/FanResponseMinimal.lean)
`stable_minimal`. This dimension lower bound is **not** asserted
for access to exact real numbers on integer profiles alone.

To see the selection argument, suppose the first measurements
interpolate arbitrary data from a chosen subset of coordinates.
Subtract the current interpolant from a new coordinate vector.
The residual w has new coordinate 1 and is invisible to all
selected rows. Use the signed lower theorem to pick one row r
with |⟨w,r⟩| ≥ c ||w||₁. Add a multiple of w to interpolate r too.
If the old inverse bound was K and each available row satisfies
|⟨v,r⟩| ≤ b ||v||₁, the new bound is at most ((c+b)K+1)/c.
Only h such steps are needed. See
[FanResponseSelect](FormalResearch/Discrete/FanResponseSelect.lean)
and its imports.

For an unknown forest this measurement is precisely the normalized
log-price change of that forest, by
[FanResponseProfile](FormalResearch/Discrete/FanResponseProfile.lean)
`legal_profile`. If two candidate profiles each have total absolute
reading error <A/2, their active counts agree exactly:
[FanResponseDecode](FormalResearch/Discrete/FanResponseDecode.lean)
`profile_decode`. This is a stability and identifiability result.
It does not give a computationally efficient way to evaluate a
pointwise price, nor a practical alphabet-size threshold.

### Checks and recovery

Rerun the root commands and `python3 -B scripts/check_triangular.py`.
Exact checks covered 234,612 cylinder inequalities at p=1/3 and
p=1/2 for all pairs of test and query degrees 2,3,4, plus
6,750 signed integer profiles. For these finite examples the script
checks matching primal and cover certificates even above the
diagonal. Optional `--lp` solved all 36 weighted instances from
scratch using SciPy. A separate elementary sign-row control checked 225 exact
pivots and 900 noisy integer recoveries. These controls do not
enter the proof.
The prior twenty scripts passed. Local build: 2,574 jobs,
1,394 named checks under the three-axiom allowlist, imports,
prohibited-token scan and fresh replay. Combined with e8dddf5:
3,024 jobs and 1,655 named checks.

## Pointwise path budgets XX: how many indexed intersections?

Continuation of c73eabb1fd80978e6b1da57d26d83b0e8facf3b6. For a 0/1 matrix,
test a named set of at most k rows by counting the columns in
their intersection. In the stronger version one can require any
pattern of positive and negative entries, and can likewise test
named sets of columns. Margins correspond to k=1.

### A sufficient order in Lean

With n columns, the positive row tests alone suffice whenever
**n < 2^k**. Two matching matrices have exactly the same columns,
including their multiplicities, up to a single permutation. Thus
on uniform alphabets at positive density **every** arity-two
pattern has exactly the same feasible caps. See
[FanTestUpper](FormalResearch/Discrete/FanTestUpper.lean)
`intersection_permutation`, `intersection_prices`.

The combinatorial input is classical: see the minimum volume
of a nonempty [k]-trade,
[Ghorbani et al., Lemma 4](https://arxiv.org/abs/1810.02296).
The proof in [FanTestVolume](FormalResearch/Discrete/FanTestVolume.lean)
uses a split coordinate. A mismatch in one signature forces
another with a deficit of the opposite sign. Split the column
multisets on a row separating these signatures. Both halves still
have a mismatch and agree on all tests through order k−1, using
subtraction in the zero half. Finally match equal fibers.

### A two-sided obstruction: intermediate checkpoint

Here is a lower construction for the fork at p=1/3. **This
checkpoint proves its parity, matching and conditional obstruction
lemmas, not the general existence of the separating prices yet.**
The script below tests the entire claim for two finite choices.

Take r even, r>k+1, r≥4. In addition to six fixed atoms, use
blocks (i,x) with i in r labels and x an even-parity r-bit
word. Distinguish labels a,b. At columns (j,y) for j=a,b
use the rule x_j + y_i = δ 1[i=j=a] modulo 2. At other
blocks use x_j=1 instead. For each test of order ≤k choose
an unseen label t distinct from a; flipping bits a,t within
block a on the opposite side identifies the answers at δ=0,1.
The permutation may depend on the test. Uniform cloning of
rational block-flat priors keeps both collections of exact counts,
including complements. See
[FanTestMatching](FormalResearch/Discrete/FanTestMatching.lean)
`parity_clone`.

The common set F consists of the two trade blocks and two fixed
letters. A quiet row has no nontrade bits set, so its two
remaining bits agree. At δ=1 every pair in F has an owner:
use an auxiliary row if a block is missing, else choose a quiet
row. Failure at every i would contradict even parity. At δ=0
the pair with all-zero and all-one tags in the two different
blocks has no such owner. See
[FanTestOwners](FormalResearch/Discrete/FanTestOwners.lean).
Charge universal and loud rows by center, other words leaving F
by full mixed pins, and F² by full later pins. If this costs 1,
the ownerless pair saves strictly by using just the core row's
mixed pin, provided the core has mass <p. See
[FanTestFork](FormalResearch/Discrete/FanTestFork.lean)
`negative_fork`.

### Reproduction and remaining steps

`python3 -B scripts/check_intersection.py` checks rational
weights, both directions of the hidden-label permutations,
strict covers and explicit unit samplers at r=4,6 (k=2,4).
There are 1,124,362 nonzero cylinder checks. These are weighted
computations, not enumerations of the cloned matrices. The
respective common denominators are 134,640,000 and 6,127,296,000.
The shortfalls of the strict covers from 1 are 3/13926400000
and 3/2491940864000. No claim about sharp size versus order.

To continue, use [FanTestLater](FormalResearch/Discrete/FanTestLater.lean)
to verify the common mass 1/6 and the outside marker bounds.
Choose small equal weights for all block and auxiliary rows,
balance the outside bill with the universal row and the density
with two fillers. For δ=1 combine high redraw, loud outside
conditioning, the full core common product and residual words
allocated to one owner each. Prove the partial pins before
cloning. The previous twenty-one controls passed. Local build:
2,591 jobs, 1,445 named checks under the three-axiom allowlist,
imports, prohibited-token scan and fresh replay. Combined with
e8dddf5: 3,041 jobs and 1,706 named checks.

## Pointwise path budgets XXI: no fixed-order rule, even for one fork

Continuation of 72cc80c593a9a63ca4e99d617dbe97f3e85569ca. The all-order separation
left open at checkpoint XX is now proved. The statement includes
an explicit, nearly matching size bound.

### How many tests of a given order suffice?

Fix p=1/3 and the two-leaf star. Let n(k) be the least square
side for which two uniform binary relations at this density
give the same answers to **every** indexed pattern query on
at most k rows, and also to every such query on columns, yet
one permits a unit sampler and the other does not. Then

    2^k ≤ n(k) ≤ 3,000,000,000 (k+6)^4 2^k.

This means log₂ n(k) = k + O(log(k+2)). The upper bound
also gives a witness size within the stated range whose
every positive multiple works. It does **not** assert all
sufficiently large admissible sizes above a given cutoff.
There is no uniform constant order of intersection data
that suffices. The polynomial factor is not claimed optimal.

See [FanTestThreshold](FormalResearch/Discrete/FanTestThreshold.lean)
`test_pair_lower`, `intersection_threshold` and
[FanTestPair](FormalResearch/Discrete/FanTestPair.lean)
`TestPair`, `test_unit`, `intersections_fail`.
A query specifies its rows and an arbitrary zero/one pattern;
the answer counts matching columns. The opposite-side queries
have the roles reversed. We are not given a labeled witness
column for each match. The lower bound on size already follows
from the classical trade-volume argument in XX.

### The two bills

Use the parity table in XX with r labels, r even, r>k+1 and
r>2, with N even-parity tags per label. Set t=1/(24(r+1)).
The common letters have mass 1/6: the two trade blocks each
weigh t/2 and the two fixed letters weigh 1/48 and 7/48−t.
The outside base weighs p−t. Each marker block weighs t.
Quiet rows have degree at most p; loud rows have **outside**
degree at least p. See
[FanTestRows](FormalResearch/Discrete/FanTestRows.lean).

Give every auxiliary and sign row the same weight
ε=1/(1000(r+2)N), for a combined charge of at most 1/1000.
The core weighs p−ε. Choose the universal row's weight
A to make the outside bill 1/4: pay it and loud rows in
full and charge ordinary exits by their two-leaf product
mass divided by p². Thus 249/1000 ≤ A ≤ 1/4. Interpolate
between two fillers accepting the first or both fixed
common letters to obtain density p. Changing δ preserves
each row's mass and common mass by a hidden-bit flip.
See [FanTestBalance](FormalResearch/Discrete/FanTestBalance.lean),
[FanTestEarlier](FormalResearch/Discrete/FanTestEarlier.lean)
and [FanTestLedger](FormalResearch/Discrete/FanTestLedger.lean)
`test_density`, `test_bill`, `test_nonunit`.
This closes the strict cover at δ=0.

For δ=1, use unnormalized row charges with total p.
The universal row uses a mandatory outside redraw,
while loud rows use the conditional outside product.
An ordinary row gets all its accepted exiting words at
the full mixed rate. For **each common word**, authorize
the core and one compatible quiet or auxiliary owner.
Their earlier masses add to p exactly. This gives charge
p(1/2)²=1/12 on common words and hence total 1/3.
On the full common pins this exhausts the later-only
budget. On mixed pins each ordinary subevent is bounded by
the accepted product, paying a factor (degree/p) for each
unfixed leaf. See [FanTestSlab](FormalResearch/Discrete/FanTestSlab.lean)
and [FanTestPrepaid](FormalResearch/Discrete/FanTestPrepaid.lean)
`award_prepaid`; the latter reduction does not need the
choice of owner to depend solely on the pinned coordinates.

On a common singleton the high and core contributions
are at most half their respective row budgets:
A/2+p/2+1/1000 < p. On pins touching the outside the
core contributes zero, so A+1/1000 < p suffices. Fillers
are unused. See [FanTestAssignment](FormalResearch/Discrete/FanTestAssignment.lean),
[FanTestCredit](FormalResearch/Discrete/FanTestCredit.lean)
and [FanTestPool](FormalResearch/Discrete/FanTestPool.lean).

### Why the exponent is one

A naive product of two common denominators would lose
the leading constant in the logarithmic cutoff. Use
one shared size instead. Set

    D = 96(r+1),    B = 1000(r+2)N,
    n = B D² (14r+10).

All later atoms have denominator dividing DN. In contrast
all row masses and common row masses have denominator
dividing **D**: a trade block split by the row is always
accepted in exactly half its signs. See
[FanTestHalfMesh](FormalResearch/Discrete/FanTestHalfMesh.lean)
and [FanTestRowMesh](FormalResearch/Discrete/FanTestRowMesh.lean).
Thus D² suffices for the normalized exit bills. Before the
filler interpolation all earlier amounts have denominator
dividing BD². Multiplying the interpolation equation by D
leaves the additional divisor 14r+10. See
[FanTestAccounts](FormalResearch/Discrete/FanTestAccounts.lean).
[FanTestExactSize](FormalResearch/Discrete/FanTestExactSize.lean)
`test_uniform_size` realizes both priors separately on
the same n letters and transports *every* pin. Choose
r≤k+4 and use N≤2^r.

### Checks and recovery

Rerun the root commands and `python3 -B scripts/check_intersection.py`.
This revision uses ε as above to share a denominator,
rather than making the exceptional total exactly 1/1000 as
in XX's finite controls. For k=2,4, the smaller actual
common denominators are 7,920,000 and 505,344,000. The script
checks that the displayed widths are multiples of these,
all the row mesh conditions and both exact covers, with
1,124,362 nonzero unit-sampler cylinders. It does not construct
large matrices in memory. Previous controls passed. Local build:
2,619 jobs, 1,562 named checks under the three-axiom allowlist,
imports, prohibited-token scan and fresh replay. Combined with
e8dddf5: 3,069 jobs and 1,823 named checks.

## Pointwise path budgets XXII: one exact number reads every branching count

Continuation of e255ecd07000baea9db3ebf243d761404aa1e5f3.

### Two cutoff-free probes

For any finite disjoint stars D write h_j for the number of earlier
vertices with j distinct later neighbors, j≥2. Write C_D(R) for the
least pointwise cap on the given finite probability space and relation.
The relations below are fixed before D, with uniform independent priors.

* **One table.** At the 2×2 OR relation (a row or a column, density
  3/4), C_D determines every h_j. Conversely, equality of all h_j
  implies equality of C_D. See
  [FanPrimeBinary](FormalResearch/Discrete/FanPrimeBinary.lean)
  `binary_decodes`.
* **One ratio.** There are two 96×96 relations R,S of density 3/16,
  with the same indexed row sums and the same indexed column sums,
  for which C_D(R)/C_D(S) has exactly the same distinguishing power.
  See [FanPrimeUniform](FormalResearch/Discrete/FanPrimeUniform.lean)
  `contrast_decodes`. The two probes are alternatives. The second
  does not purport to be an elementary switch.

Neither statement needs any upper bound on the degrees, the number
of centers, or their multiplicities. Isolates and single-edge stars
are invisible. The conclusion is about **exact rational readings
on integer profiles**, not a stable linear inverse on real profiles
as in XIX. No complexity claim is made for computing a price given
an arbitrary instance.

### Why these particular probes work

For the binary relation the exact OR formula gives inverse star
price H_j=(2/3)(1+(2/3)^j). Thus

    C_D = ∏_{j≥2} ( 3^{j+1} / [2(3^j+2^j)] )^{h_j}.

For the other pair take disjoint eight-letter blocks U,V of the 96
later letters. Initially 84 earlier letters accept exactly U, and
the other 12 accept its complement. Change 9 of each group to use
V in place of U. This changes exactly 288 incidences, preserving both
indexed margins. The two inverse prices for j≥2 are

    H_j(R)=2/3+(4/9)^j,       H_j(S)=2/3+(3/2)(4/9)^j.

For either table, the high centers pay 2/3, using an iid law outside
both U and V. This is feasible because the outside has mass 5/6,
well above p=3/16. The U-only group pays the entire common word at
the later pin rate. After the change, add all V-only words on the
9 switched low letters at their mixed rate. The low groups and the
high group use pairwise disjoint supports on every nonempty later
pin. At the empty pin their combined cost is at most 26/27.
Matching upper covers for the retained mass use exactly those three
kinds of pins. See [FanPrimePay](FormalResearch/Discrete/FanPrimePay.lean),
[FanPrimeCover](FormalResearch/Discrete/FanPrimeCover.lean) and
[FanPrimeValue](FormalResearch/Discrete/FanPrimeValue.lean).
With T_j=3^j+2^j, the single-star price ratio is 3 T_{2j−2}/T_{2j−1}.

### The arithmetic ingredient is classical

Every T_n (n≥1) has a prime factor absent from all earlier positive
indices. This is a special case of the primitive-divisor theorem;
see K. Zsigmondy, [Zur Theorie der Potenzreste](https://zenodo.org/records/2131326),
Monatshefte für Mathematik und Physik 3 (1892), 265–284. The Lean
proof derives exactly the needed instance rather than assuming it.

Write n=c m with c a power of two and m odd. Möbius inversion of
log T_{c j} on divisors j of m gives a sum strictly larger than
c φ(m)−2: the total normalized error is bounded by the geometric
series in 2/3. For each prime p dividing T_n, p≥5, put
t=ord_p(−(3/2)^c). Lifting the exponent gives the inverted valuation
zero except at m=t or m=t p^a, a≥1. In the latter case its value
is one, and p has to be the largest prime divisor of m since t divides
p−1. But log p < c φ(m)−2 in that case, since φ(m)≥p−1.
Hence m=t must occur (n=1 is immediate). Comparing powers equal
to −1 modulo p excludes every earlier index, even with a different
two-part. See [FanPrimeLog](FormalResearch/Discrete/FanPrimeLog.lean),
[FanPrimeValuation](FormalResearch/Discrete/FanPrimeValuation.lean),
[FanPrimeLast](FormalResearch/Discrete/FanPrimeLast.lean) and
[FanPrimeFresh](FormalResearch/Discrete/FanPrimeFresh.lean)
`plus_primitive`.

Now compare two readings at their largest differing degree.
Cross-multiplication and the new prime in the corresponding denominator
force equality of those multiplicities. This works even when the
new prime occurs to higher order. See
[FanPrimeInjective](FormalResearch/Discrete/FanPrimeInjective.lean)
`reading_injective`, `fork_ladder` and `contrast_ladder`.

### Resolution and decoding

Let N bound the number of vertices in stars with at least two leaves,
that is, ∑_{j≥2}(j+1)h_j. The reduced numerator of the OR price is
**exactly** three to this active size. Inverse prices therefore lie on
the mesh 3^(−N). For the contrast, the numerator and denominator
are both at most 9^N, so distinct readings differ by at least 81^(−N).
See [FanPrimePrecision](FormalResearch/Discrete/FanPrimePrecision.lean)
`binary_reduced`, [FanPrimeSpacing](FormalResearch/Discrete/FanPrimeSpacing.lean)
`binary_spacing`, and [FanPrimeHeight](FormalResearch/Discrete/FanPrimeHeight.lean)
`ratio_spacing`.

Conversely, (d,d+2) and (d+1,d+1) each use two centers and 2d+2
leaves. The difference of their **inverse** binary prices is exactly
(4/81)(2/3)^d. The absolute difference of their contrasts is at most
3(4/9)^d. See [FanPrimeClose](FormalResearch/Discrete/FanPrimeClose.lean)
and [FanPrimeNoise](FormalResearch/Discrete/FanPrimeNoise.lean).
Thus Θ(N) fractional bits are sufficient and necessary in order
for guaranteed separation under arbitrary absolute observation error,
even for the pair of readings together. This does not claim optimal
constants in the exponent.

The independent decoder in `scripts/check_probe.py` needs no
factorization: descend from the bit length of the reduced denominator
and peel off the full token as many times as it divides. No token at
a larger absent degree can divide what remains, by its new prime.
All denominator tokens survive reduction: for the contrast, odd and
even indices of T cannot share primes by the same parity argument.
The decoder is an auxiliary implementation, not a Lean runtime claim.

### Checkpoint

Rerun the root commands and `python3 -B scripts/check_probe.py`.
The script checks the explicit 96×96 margins, 9,560 nonzero packing
cylinders at degrees 2 through 6, 2,004 exact decoding round trips,
and 200 equal-size comparisons. Previous controls passed. Standalone:
2,956 jobs, fresh replay, imports, prohibited-token scan and 1,652
named checks under the three-axiom allowlist. Combined with e8dddf5:
3,105 jobs and 1,913 named checks. Next question: how large must
a uniform table be for a robust distinction between large degrees?

## Pointwise path budgets XXIII: exact resolution on a finite alphabet

Continuation of bd7a04b96a06483a779d09022be9d7c3a061fd8d.
This answers the last question in XXII for single stars, in a different
observation model: multiplicative rather than absolute error. Let
C_j(R) denote the least simultaneous cap on one j-leaf star; the ratio
below means C_k(R)/C_j(R), **for the same relation and the same priors**.
In particular, this is not a bound for ratios across arbitrary relations.

### A sharp envelope and a finite maximizer

For n≥2 and d≥2 put

    Q = n(n−1)/(n(n−1)+1),   U = n−1+1/n,
    B(d) = min(U, 1+(n−1) Q^d).

For uniform n×n relations of any density strictly between zero and one,
the supremum of C_k(R)/C_j(R) over all such R and **all** j,k≥d is
exactly B(d). See [FanTailSup](FormalResearch/Discrete/FanTailSup.lean)
`width_exact`. The table with a single universal row and the remaining
rows all missing the same column has C_j=U/B(j) for every j≥2. Thus j=d
and k→∞ suffice. We do not infer attainment at finite k.

If d/n²−log n→x in ℝ, even taking k=2d gives limiting maximum
1+exp(−x), attained in the limit by the same table
([FanTailDouble](FormalResearch/Discrete/FanTailDouble.lean)
`doubling_transition`). Moreover the **exact** maximum for k=2d is
eventually B(d)/B(2d), attained precisely when there is one universal
row and each other row misses one entry, at arbitrary column positions.
[FanTailRigidity](FormalResearch/Discrete/FanTailRigidity.lean)
`doubling_exact` proves the finite statement assuming `widthRoom`;
`doubling_rigidity` shows it applies eventually along every such sequence.
The criterion is sufficient, not claimed necessary for any given n,d.

### Proof map

For arbitrary finite independent priors write p for density, H_j=1/C_j,
a for the earlier mass of rows with conditional degree b≥p (including
ties), and q for an upper bound on b/p on the other rows. Then

    min(p,a) ≤ p H_j ≤ min(p,a+(1−a) q^j).

The lower bound uses the simultaneous offer construction; the upper
uses the mixed full-cylinder cover. The surviving mass a is positive.
Thus every fixed relation has exponentially vanishing tail oscillation
([FanTailRatio](FormalResearch/Discrete/FanTailRatio.lean)
`fixed_relation_decay`). For a uniform n×n table, any low row falls
short of p by at least 1/n² and has b≤1−1/n, giving q=Q.
Also a≥1/n and p≤Ua. These inequalities give `width_upper`.
The OR formula gives equality in the limiting comparison. In fact
every listed row profile has the same price at every degree, by
squeezing between the prescribed-mass lower and the mixed upper bounds
([FanTailRegular](FormalResearch/Discrete/FanTailRegular.lean)).

Outside that profile either a≥2/n or every low row misses at least two
columns. The former cuts the residual coefficient by at least half;
in the latter case the sharp low ratio drops by a relative factor
at least 1+1/n³. Bernoulli gives a relative saving of at least
1+min(1,d/n³) on raising to d. The strict condition
1+(n−1)Q^(2d)<(1+u)(1−Q^d) for some 0≤u≤min(1,d/n³) absorbs the
finite denominator B(2d). It holds in the window because n Q^d→exp(−x)
and d/n²→∞. See [FanTailDefect](FormalResearch/Discrete/FanTailDefect.lean)
and [FanTailRoom](FormalResearch/Discrete/FanTailRoom.lean).

### Checks and recovery

Rerun the root build, named audit, fresh kernel replay, import check and
`python3 -B scripts/check_width.py`. The independent script tests
28,152 exact row-vector envelopes, including 14,080 finite rigidity
checks, and 20 numerical window diagnostics; it does not enumerate
pin LPs. No computational check is a proof premise. The 19 modules
from FanTailBase to FanTailRigidity and the control script were
recovered from the earlier work in this direction. The two import
and audit prefixes and all inherited Lean sources were compared with
the exact parent tree before continuing.
Standalone verification on Lean 4.33.0 / the pinned Mathlib revision:
`lake build` (2,975 cached and built jobs), `lake env lean FormalResearch/Audit.lean`
(1,706 named checks under the three-axiom allowlist), `lake env leanchecker
--fresh FormalResearch`, `python3 scripts/check_imports.py`, and the
prohibited-token scan passed. A comparison of neighboring degrees needs a
different argument: the upper envelope does not by itself control small
differences of two nearby prices.

## Pointwise path budgets XXIV: the exact response to one more leaf

Continuation of d3a2803a0cbb412650ef4401af4c3260c3bb4328.
Use the same C_j, n, Q, U, B as in XXIII. All results concern one
relation with fixed priors across the degree comparison. This section
answers the finite-gap question, including a gap of one. No priority claim.

### Finite maximum and equality

Take n≥2, integers k>d≥2, and assume

    Q^d < 1/2,       1 + 3n Q^d < d/n².                       (stepRoom)

Among **all** Boolean n×n relations of density 0<P<1 with uniform
priors, the maximum of C_k/C_d is B(d)/B(k). A table is a maximizer
if and only if one row is full and every other row omits exactly one
entry. The missing entries may lie in arbitrary columns. See
[FanStepExact](FormalResearch/Discrete/FanStepExact.lean)
`all_pairs_exact` (greatest element, not just a supremum). The
sufficient condition involves only d, so **all** pairs starting at
or above d have the same maximizers. It is not claimed necessary.

Two bounds on C_j separately would not settle even the first step.
For n=4,d=32 the profile (2,2,2,3) of row cardinalities has low ratio
8/9. Bounding P/C_d above by the mixed cover and P/C_{d+1} below
by the surviving mass would allow an excess of 3(8/9)^32 > 0.069,
whereas the true maximum is B(32)/B(33)−1 < 0.015. Here stepRoom
already holds. This is a failure of that comparison, not a
counterexample to either individual bound.

### A difference estimate independent of the finite-alphabet argument

For arbitrary finite independent priors α,β and 0<P<1, put H_j=1/C_j,
b_i=β(neighbors of i), q_i=b_i/P, a=α{i:b_i≥P} (ties survive), and
M_j=∑_{b_i<P} α_i q_i^j. For **every** k≥d≥2,

    0 ≤ P(H_d−H_k) ≤ M_d−M_k.

See [FanStepDifference](FormalResearch/Discrete/FanStepDifference.lean)
`star_difference`. Even if neither mixed cover is exact, its decrease
bounds the actual decrease. To extend an optimal d-star law, retain
a fraction min(1,q_i) on center i and put one more leaf at a fresh slot,
drawing conditionally from β on its allowed letters. Zero-degree rows
have zero retention. For any pin the new slot is either untested or
costs a factor P paid for by the retention. This does not require the
old leaf coordinates to be conditionally independent.
[FanStepTransfer](FormalResearch/Discrete/FanStepTransfer.lean)
`extension_retention` proves feasibility after rescaling, including the
zero retained mass case. For the loss, a mixed pin on the center
and all d leaves implies P H_d ν[center=i] ≤ α_i q_i^d. Sum over
the low rows and telescope.

If a≥P all prices are one. Otherwise, discounting the low rows by
the common factor (P−a)/(1−a) in the offer construction gives
P H_j ≥ a+(P−a)M_j/(1−a) (`moment_floor`). Thus for L>0 and b≤a,
a sufficient condition for C_{d+1}/C_d < 1+L is that every low q satisfy

    (1−b) q^d (1−q) < L [b+(P−b)q^(d+1)].

This is [FanStepAverage](FormalResearch/Discrete/FanStepAverage.lean)
`contrast_from_rows`, by averaging and using the difference estimate.

### Why the row inequality is strict on all other tables

Now take uniform square tables. Set L=B(d)/B(d+1)−1 and
ε=(1−q)/(1−Q)−1≥0. The mesh gives P n²(1−q)≥1,
hence 1−P≤1/n+ε. If P≤(n−1)/n, each low row misses at least
two cells, so ε≥1/n; take A=1. For a higher density outside the
maximizing profile there are at least two surviving rows; take A=2.
In either case A≤na, n(1−P)≤A−1+2nε, and ε>0 or A>1.

Use (1+ε)Q=q+ε to bound (1+ε)[1+(n−1)Q^(d+1)] above by

    1+ε + Q^d [3nε+2(A−1)] + Q^d (nP−A)q
      < A(1+dε/n²) + Q^d (nP−A)q.

The strict inequality is stepRoom. Multiplication by q^d and
Bernoulli's q^d(1+dε/n²)≤Q^d give the required row inequality
with b=A/n (q=0 is immediate). See
[FanStepStrict](FormalResearch/Discrete/FanStepStrict.lean)
`step_compare` and `irregular_step`. Thus H_j/B(j) strictly increases
outside the maximizing profile; on that profile it is constant by XXIII.

### Relative asymptotics over the full range of gaps

Suppose n→∞, d/n²−log n→x in ℝ, and h is **any** sequence of positive
integer gaps. Then stepRoom holds eventually and

    max_R C_{d+h}(R)/C_d(R) − 1
        ~ (1−exp(−h/n²)) / (exp x + exp(−h/n²)).

The ratio of the two sides tends to one, even if h=1 or h/n² has
no limit. With A=(n−1)Q^d the finite ratio lies between
min(1,A exp x) and (1+2/n)(1+|A exp x−1|+2A/n), by
[FanStepProfile](FormalResearch/Discrete/FanStepProfile.lean)
`profile_finite` under stepRoom and `profile_relative` for the limit.
The exact excess is (1−Q^h)/(1/A+Q^h); the proof controls the
complement directly, rather than subtracting two asymptotic prices.

In particular the adjacent excess multiplied by n² tends to
1/(1+exp x), as does the excess divided by h/n² whenever h=o(n²).
For h/n²→y finite the maximum itself tends to
(1+exp(−x))/(1+exp(−x−y)). See
[FanStepLimits](FormalResearch/Discrete/FanStepLimits.lean)
`adjacent_limit`, `gap_microscopic`, `gap_macroscopic`.

### Reproduction

The 15 new proof modules run from FanStepSlot through FanStepLimits.
The independent control `python3 -B scripts/check_steps.py` tests
14,076 exact row profiles, 13,173 strict scalar inequalities and 160
floating diagnostics. Add `--lp` with SciPy to solve 234 numerical pin
LPs for all 5 nontrivial 2×2 and 34 nontrivial 3×3 row/column orbits at
six degrees each. These use exchangeable leaf histograms and
hypergeometric pin probabilities, not an assumed formula for C_j.
No numerical test is a Lean premise.
Standalone checks on the pinned Lean and Mathlib versions:
`lake build` (2,990 cached and built jobs), `lake env lean
FormalResearch/Audit.lean` (1,759 named checks under the standard
three-axiom allowlist), `lake env leanchecker --fresh FormalResearch`,
`python3 scripts/check_imports.py`, prohibited-token scan and
`python3 -B scripts/check_steps.py --lp` all passed.

## Pointwise path budgets XXV: a free star can incur the full loss in one step

Continuation of 22b79ae2e1f5f3f4c20a4ac0b3b63ee9f9d5956e.
The small adjacent change in XXIV is not uniform in alphabet size.
This section concerns the same simultaneous pointwise caps, not the
entropy inequality. Fix the two priors and the table across every
comparison. There is no claim of priority.

### Two sharp results

Write H_j=1/C_j, u_j=j^(−1/(j−1)), L_j=1/(1−u_j+u_j^j) for j≥2.
The sharp universal cap L_j is the one from the first pointwise section.

1. For **each k≥3 and real y**, y<L_k if and only if, for every
   sufficiently large n, some uniform n×n Boolean relation of
   density 0<P<1 admits the unit cap at **all degrees 1 through
   k−1**, but no cap y at degree k. This is
   [FanJumpSharp](FormalResearch/Discrete/FanJumpSharp.lean)
   `jump_saturation`, stated with the actual simultaneous pin constraints.
   For every fixed k>d≥2, max C_k/C_d tends to L_k as n→∞.
   For arbitrary finite priors the ratio is always **strictly** less
   than L_k (`jump_strict`). Thus L_k is a supremum and not a maximum,
   even allowing the alphabet and laws to vary.
2. With d→∞, any fixed gap h≥1 and arbitrary widths n=n(d)≥2,
   if log n / d → s finite, then

       max_R C_{d+h}(R) / C_d(R) → exp(hs).

   If log n / d → ∞, the maximum tends to ∞. In the finite positive
   regime every strict constant below the limit can eventually be
   exceeded with C_d=1. See
   [FanJumpGrowth](FormalResearch/Discrete/FanJumpGrowth.lean)
   `peak_growth`, `free_exponential`, `peak_superexponential`.
   The maximum is over uniform n×n tables with 0<P<1. No control of
   the rate of divergence at superexponential widths is assumed.

### Why the size of the change is limited

For arbitrary finite independent priors α,β let

    m_i = min(1,α_i/P),    M = ∑ m_i ≤ min(n,1/P),
    q_i = min(1,β(neighbors of i)/P).

For **all** k≥d≥2,

    (H_d/M)^k ≤ (H_k/M)^d,
    (C_k/C_d)^k ≤ (M/H_k)^(k−d) ≤ (min(n,1/P) L_k)^(k−d).

A constant jump over a fixed number of leaves therefore requires
both an exponentially large alphabet and exponentially small density.
This is a restriction on arbitrary priors, not just uniform inputs.
For instance on two letters C₃/C₂<3/2, even though a binary OR
suffices for the sharp universal price at each fixed degree.

Take an optimal d-star law and put x_i=H_d times its center mass.
The empty, center-only, allowed-leaves-only and mixed tests give
x_i≤m_i q_i^d. The leaves-only event for row i contains every
satisfying assignment centered at i; one must not multiply its
bound by the prior center mass. By the extension of XXIV,
∑ x_i q_i≤H_{d+1}. For any t≥0, the tangent to t^(d+1) gives

    (d+1)t x_i ≤ d x_i q_i + m_i t^(d+1).

Sum and set t=H_{d+1}/H_d. This gives the first inequality for
k=d+1; iterate in integer powers. See `tag_clipped`, `jump_line`,
[FanJumpRoot](FormalResearch/Discrete/FanJumpRoot.lean) `jump_root`
and [FanJumpBound](FormalResearch/Discrete/FanJumpBound.lean)
`jump_ratio`, `jump_bound`. For strictness, the binary formula of
XI beats 1−u_j+u_j^j strictly at every 0<P<1; check both branches
at its minimizing argument. This is
[FanJumpStrict](FormalResearch/Discrete/FanJumpStrict.lean).
The growth upper bound follows by taking logs and using log L_j=o(j).

### Matching construction and an exact finite counterexample

If every row i accepts its own letter i and β_i≥P q_i, then
H_j=min(1, ∑ m_i q_i^j) for **every** j≥2. Use the constant word
of letter i on row i. Any nonempty leaf pin matches at most one
such row, and mixed pins are paid separately; scale all masses down
together if needed. No independent-leaf hypothesis on competitors.
See [FanJumpFormula](FormalResearch/Discrete/FanJumpFormula.lean)
`bill_exact`.

Choose integers 1≤T≤S<C, H=C−S, N≥1, n≥(N+1)C². Partition rows and
columns as follows; the N tags are separate labels.

| Label | Row count | Column count | Accepted labels |
|---|---:|---:|---|
| Full | H | n−S−NT | all |
| Main | n−H−NC | S | main only |
| Each tag | C | T | its own tag only |

The actual density P is L/n, where L=C−[HS+NC(S−T)]/n. This is
not replaced by C/n. Cloning the integer blocks on any n-element
set and applying the formula above gives, simultaneously,

    H_j = min(1, H/L + (S/L)^j + N(T/L)^j).

See [FanJumpSquare](FormalResearch/Discrete/FanJumpSquare.lean)
`jump_square`. With n=500000, N=420, H=10, S=13, C=23 and T=1,
C₂=1 and C₃=4509882252567/2980807300000>3/2 by the formula.
The strict separation, including the two-letter upper bound, is
proved in [FanJumpWitness](FormalResearch/Discrete/FanJumpWitness.lean)
`two_letter_jump`, `jump_example`. This refutes a binary reduction
for the ratio; it does not refute XI.

Put q=T/C, u=S/C and N=ceil(q^(−d)). Then H_d=1, and if
n≥(q^(−d)+2)C² a sufficient test for the ratio to exceed y is

    y[1−u+u^k+q^(k−d)+q^k] < 1−k(q^(−d)+2)C/n.

The extra q^k pays the integer ceiling. The right side follows by
Bernoulli from L/C≥1−(N+1)C/n. See
[FanJumpFree](FormalResearch/Discrete/FanJumpFree.lean) `jump_free`.
For fixed k take T=1, S=floor(u_k C), then C large, then n large.
At log n/d→s>0 and fixed h take rational q just above exp(−s)
and u close to one. The error then vanishes geometrically, as does u^k.
This argument uses integers at every finite width, not a continuity
assumption about the optimum of the pin program.

### Independent checks and recovery

Run `python3 -B scripts/check_jumps.py --lp`. The control tests 3,842
rational block prices, 2,880 finite comparison inequalities and 36
floating limit diagnostics. With SciPy it additionally solves 417
uncompressed weighted pin programs with 96,276 constraints, checking
417 degree pairs and 111 equalities under the dedicated-letter
hypothesis. These computations are not Lean premises.

The 23 new modules run from FanJumpRows through FanJumpWitness.
Using the pinned toolchain and Mathlib: `lake build` (3,013 cached
and built jobs), `lake env lean FormalResearch/Audit.lean` (1,823
named checks, only propext, Classical.choice and Quot.sound),
`lake env leanchecker --fresh FormalResearch`,
`python3 scripts/check_imports.py`, the proof-token scan and
`python3 -B scripts/check_jumps.py --lp` all passed.

## Pointwise path budgets XXVI: the entire fixed-gap crossover

Continuation of 064a10fa18661ace402a203bda77d08c7b220150. This is a new
comparison problem suggested by XXV, not part of Lee's question.
The proof is for the same simultaneous-cap optimum over **all**
supported laws. Write C_j for its price, H_j=1/C_j, L_j for the
sharp universal price and c_j=1/L_j=1−u_j+u_j^j.

### Result

For any **fixed** positive integer h, k=d+h, and every sequence of
uniform square sizes n≥2 as d tends to infinity,

    [max_R C_k(R)/C_d(R)] · [c_k + n^(−h/d)] → 1.

The maximum is over actual Boolean relations with 0<P<1. The error
is relative, even for one extra leaf. There is no convergence
hypothesis on n or on its logarithm. The upper bound is uniform
over all finite product priors, and n there may even be replaced by
any B≥M, where M=∑ min(1,α_i/P)≤min(n,1/P) as in XXV. For every
fixed 0≤x<1, simultaneously for all sufficiently large d and all n≥2,
some uniform table has cap 1 at **each** degree 1 through d but no cap
x/(c_k+n^(−h/d)) at degree k. See
[`ramp_upper`](FormalResearch/Discrete/FanRampUpper.lean),
[`ramp_caps`](FormalResearch/Discrete/FanRampLower.lean) and
[`ramp_profile`, `ramp_relative`](FormalResearch/Discrete/FanRampProfile.lean).

Writing w=h log n/d−log L_k, the maximum divided by L_k tends to
1/(1+exp(−s)) **iff** w→s finite. This fraction tends to one **iff**
w→+∞. The maximum divided by n^(h/d) tends to one **iff** w→−∞.
These are `ramp_logistic_iff`, `ramp_saturated_iff` and
`ramp_exponential_iff` in
[FanRampEnds](FormalResearch/Discrete/FanRampEnds.lean).
In particular, at n^(h/d)∼L_k the answer is half of L_k,
not the minimum of the two separate estimates. This is not a finite
identity; for fixed n and large d the displayed approximation may
be below one while monotonicity requires the true maximum to be
at least one. XXIV gives finer *excess* estimates in a different
regime. No uniformity in a growing h is claimed here.

### Two upper bounds that can be added

Let A=min(1, α{b_i≥P}/P). By the premium-row argument from XI–XIII,

    H_k ≥ A + (1−A)^k.

A second bound comes from taking an optimal assignment law one
degree lower, retaining row i with probability min(1,b_i/P), and
drawing the last leaf on its allowed set as in XXIV. Discard its
high-row contribution and replenish it by independent conditionals,
with total scaled mass A. Every mixed pin sees disjoint rows.
A pin without the center can see both parts, so pay by multiplying
the low contribution by 1−A. This is
[`restore_prepaid`](FormalResearch/Discrete/FanRampRepair.lean).
Truncating at ratio t∈[0,1] discards at most M t^j at stage j by
XXV. Iterate the resulting affine inequality; this gives

    H_d [A+(1−A)^(h+1) t^h] ≤ H_k + h M t^d.

See [FanRampStep](FormalResearch/Discrete/FanRampStep.lean)
`refill_normal`. Merely taking the larger of these bounds loses
a constant. Instead take weight θ∈(0,1] on the first and 1−θ on
the second. The first, multiplied by H_d≤1, still has the same
premium term as the second. The tangent at
exp((log θ)/k)·(1−A) gives
A+θ(1−A)^k ≥ c_k+(log θ)/k. Bernoulli and A≤H_k now give

    (C_k/C_d) [c_k + (log θ)/k + (1−θ)t^h]
      ≤ 1 + (h+1)t^h + h B t^d L_k.

See [FanRampClip](FormalResearch/Discrete/FanRampClip.lean)
`ramp_floor`, `tilted_joint` and
[FanRampContrast](FormalResearch/Discrete/FanRampContrast.lean)
`tilted_contrast`. Take t=(Bk)^(−1/d). For X=C_k/C_d,
XXV gives X B^(−h/d) ≤ exp(h log L_k/k). If X≤(h+1)/θ,
X c_k is negligible. Otherwise absorb (h+1)t^h into θ X B^(−h/d).
Since L_k/k→0, the resulting uniform ceiling tends to 1+2θ.
Take θ arbitrarily small *after* fixing it.
See `ramp_ceiling` and `ramp_ceiling_limit`.

### A single explicit family

Take the blocks of XXV with C=k, S=floor(k u_k),
T=1+floor(k (k³/n)^(1/d)), q=T/k and N=ceil(q^(−d)).
If T>S, then n^(−h/d) is already close to one; use a table
accepting exactly one common column on all rows, with H_d=1.
Otherwise, n q^d≥k³ absorbs all integer room requirements and
the true density correction costs at most 3/k. The trial expression
in XXV is at most

    c_k + (h+2)/k + n^(−h/d) k^(3h/d).

Rounding the main block down can only decrease its power term;
rounding the tag up costs at most h/k on its h-th power. The
extra tag costs at most u_k^k≤1/k. Thus the loss relative to
the displayed target tends to zero **uniformly** in n.
See [FanRampGrid](FormalResearch/Discrete/FanRampGrid.lean)
`ramp_test`, [FanRampRoom](FormalResearch/Discrete/FanRampRoom.lean)
`ramp_room`, [FanRampTest](FormalResearch/Discrete/FanRampTest.lean)
`ramp_trial` and [FanRampLower](FormalResearch/Discrete/FanRampLower.lean)
`ramp_free`.

### Independent checks and recovery

Run `python3 -B scripts/check_ramp.py --lp` with SciPy.
It uses exact integer root tests, then checks 95 block pairs
(91 strict increases) and 97 fallbacks. Separately, 176 scaled
logarithmic diagnostics include the crossover and both tails.
423 uncompressed LPs with 88,158 pins on independent weighted
tables give 423 comparisons and 8,883 refill inequalities.
These checks are controls, not hypotheses of the Lean proof.

The 17 proof modules from FanRampFloor through FanRampEnds were
checked with the same pinned versions. `lake build` (3,030 cached
and built jobs), `lake env lean FormalResearch/Audit.lean`
(1,883 named checks under the three-axiom allowlist),
`lake env leanchecker --fresh FormalResearch`,
`python3 scripts/check_imports.py`, proof-token scan and the above
independent controls passed.

## Pointwise path budgets XXVII: all widths and degree pairs with arbitrary priors

This continues 841cde317009e78f4e6b590cd1072de072e8b241. The quantifiers change here:
the two independent priors can now be optimized, not just the relation.
A result in this model does not assert the same asymptotics on
uniform square tables. There is no uniform lower bound on edge
density. The sampling law under comparison can still correlate all
vertices, and must satisfy every pointwise pin at once.

### One explicit scalar, one fixed support

For n≥2 and 2≤d<k let W(n,d,k) be the supremum of C_k/C_d over
all n-letter alphabets, their two product priors and Boolean
relations with 0<P<1. The **same** instance is used for both prices.
Put m=n−1, c=c_k=1/L_k, h=k−d and

    u = min( m^(−1/d), (d c/(h m))^(1/k) ),
    D = m u^d / (c + m u^k).

Then **W≥D at each finite triple**, and

    W(n,d,k) / D → 1     as k→∞, uniformly in n≥2 and 2≤d<k.

In particular d can remain fixed. There is no bounded-ratio,
fixed-gap or convergent-width assumption. For each desired factor
y>1 there is a threshold on k alone after which one can choose
two priors on the **single table** with a full row and all other
rows accepting just their own diagonal entry. Their price ratio
beats every competitor on at most n letters up to the factor y.
Only the priors vary with the two degrees, size and precision,
not the competitor.

The finite lower and the relative optimum are
[`wide_lower`](FormalResearch/Discrete/FanWideLower.lean) and
[`weighted_lower`, `weighted_profile`](FormalResearch/Discrete/FanWidePeak.lean).
The formal alphabet size is N+2 (so m=N+1).
[`wide_upper`](FormalResearch/Discrete/FanWideUpper.lean) and
[`universal_jump_table`](FormalResearch/Discrete/FanWideUniversal.lean)
give the simultaneous quantifiers. These are statements about all
finite laws, not bounds on the performance of a particular LP solver.

### Strict alphabet hierarchy

For k=2d, abbreviate L=L_{2d}. The scalar reduces exactly to

    D = sqrt(mL)/2      if m≤L,
        mL/(m+L)        if m≥L.

Thus for each fixed n, W(n,d,2d)²/L → (n−1)/4. On **every**
strictly larger alphabet the single table above eventually beats
all smaller-alphabet tables and priors. Even n=2 gives unbounded
doubling response, in contrast to fixed uniform priors in XXIII.
This does not contradict the binary sharp cap at a single degree.
See [`double_model`](FormalResearch/Discrete/FanWideDouble.lean)
and [`weighted_double`, `double_fixed`, `double_strict`](FormalResearch/Discrete/FanWideStrict.lean).

### Why an alphabet loses one whole letter

Track the center masses x_i of an optimal d-star law, scaled to
sum H_d. The row-wise pin bounds give x_i≤q_i^d with
q_i=min(1,b_i/P). Transport through all h new leaves without
intermediate reoptimization. Each row has final scaled mass
**exactly** x_i q_i^h. Restore high rows just once, as in XXVI.
The low set S={i:b_i<P} has at most m members since someone
attains the mean. Define q by ∑_{i∈S} x_i=m q^d. A common tangent

    k q^h x_i ≤ d x_i q_i^h + h q^k

gives ∑_{i∈S} x_i q_i^h ≥ m q^k after summation. Writing
A=min(1,α{b_i≥P}/P), this yields the coupled inequalities

    H_d ≤ A + m q^d,       H_k ≥ A + (1−A) m q^k,       m q^d ≤ 1.

See [`flow_many`, `flow_refill`](FormalResearch/Discrete/FanWideTrace.lean),
[`wide_moment`](FormalResearch/Discrete/FanWideMoment.lean) and
[`wide_reduce`](FormalResearch/Discrete/FanWideReduce.lean).
Dropping the subtraction of one letter would lose a genuine
constant for fixed alphabets.

### Two upper regimes, without a gap restriction

The scalar D maximizes min(1,m q^d)/(c+m q^k) over q≥0.
At u, either m u^d=1 or h m u^k=d c; the same power tangent
proves optimality in both cases. See
[`wide_arg`](FormalResearch/Discrete/FanWideModel.lean) and
[`wide_opt_all`](FormalResearch/Discrete/FanWideOpt.lean).

Take fixed 0<θ≤1/4. The tilted premium estimate of XXVI gives
A+θ H_k≥c+(log θ)/k≥(1−θ)c eventually because L_k/k→0.
If A≥θ then X=C_k/C_d≤1/θ. Otherwise the coupled inequalities
give X≤1+(1+θ)D/(1−θ). This controls all D≥1/θ².
For smaller D the additive error is not negligible. Write t=h/k.
The row-count bound and the scalar trial q=(θ m L_k)^(−1/k)
give, respectively,

    X ≤ (2 m L_k)^t,
    min(θ L_k, (θ m L_k)^t) ≤ (1+θ) D.

As k grows, a bounded D forces the second branch and t uniformly
small, so (2/θ)^t≤1+θ eventually. This also covers h→∞.
See [`wide_additive`](FormalResearch/Discrete/FanWideLarge.lean),
[`wide_coarse`, `wide_probe`](FormalResearch/Discrete/FanWideCoarse.lean)
and [`wide_small`](FormalResearch/Discrete/FanWideSmall.lean).

### A lower bound with no rounding loss

Take s=max(u,u_k) where u_k is the clipping corner. On the fixed
table use one full row, one distinguished diagonal entry and m−1
ordinary diagonal entries. For a real scale r tending to infinity
the center probabilities are (1−s)/r, 1−(1−s+m−1)/r and 1/r
per ordinary entry. The leaf probabilities are 1−(s+(m−1)u)/r,
s/r and u/r per ordinary entry. Their true edge density divided
by 1/r tends to one. The dedicated-column equality of XXV gives

    H_j → min(1, 1−s+s^j+(m−1)u^j).

This is at least m u^d at d and at most c+m u^k at k. Raising
the distinguished entry to the clipping corner if necessary
keeps its full starting contribution. If u=1, D≤1 and the
lower bound needs no limit. All strict tests below D use finite,
positive-density witnesses; no attainment at zero is assumed.
See [`wide_sample`](FormalResearch/Discrete/FanWideBlocks.lean),
[`wide_trial`](FormalResearch/Discrete/FanWideTrial.lean) and
[`wide_contact`](FormalResearch/Discrete/FanWideLower.lean).

### Checks, negative control and recovery

`python3 -B scripts/check_wide.py --lp` checks 1,050 rational
degree pairs, 175 scalar profiles with 350,350 independent trials,
and 516 uncompressed LPs with 225,310 pins, 933 comparisons and
104 dedicated equalities. These are independent controls.
The approximation is **not** an exact finite identity. For n=2,
d=2, k=8, the full-row/diagonal relation with earlier probabilities
(1/16,15/16) and later probabilities (13/16,3/16) gives the ratio
10561676744005/4903947862837>2. Yet D<2: c₈>1/4 since
8(3/4)⁷>1, and 2(1/4+x⁴)−x≥1/8 for x≥0 by the tangent
at 1/2, applied with x=q².

The 17 proof files from FanWideFlow through FanWideStrict passed
the pinned `lake build` (3,047 cached and built jobs),
`lake env lean FormalResearch/Audit.lean` (1,927 named checks;
only propext, Classical.choice and Quot.sound),
`lake env leanchecker --fresh FormalResearch`,
`python3 scripts/check_imports.py`, proof-token scan and the
controls above. No priority claim.

## Pointwise path budgets XXVIII: exact binary comparisons and attained dilation

This continues `ccf5b79c1db44665a3c9124a8855cd87e10b2990`. In XXVII the unrestricted result
was asymptotic. For **two letters** the following results are exact
at every finite pair of degrees 2≤d<k. Unless explicitly stated,
priors on the two parts are arbitrary and independent, 0<P<1,
and all prices C_j=1/H_j refer to the same table and priors.
The sampled assignment need not be independent.

### Which binary table is worst?

Put F_j(q)=1−q+q^j. The unrestricted supremum W(2,d,k) is
F_d(r)/F_k(r), where r is the unique root in (0,1) of

    d − (d−1)r − k r^(k−d) + (k−1)r^(k−d+1) − (k−d)r^k = 0.

**No positive-density input attains it.** A fixed full-row plus
one-cell support approaches it. See
[`duo_unique`, `duo_maximum`](FormalResearch/Discrete/FanDuoMaximum.lean)
and [`duo_exact`](FormalResearch/Discrete/FanDuoExact.lean).
The proof uses contact and two power tangents; a numerical root
finder is not part of the proof.

In sharp contrast, if C_d=1 is required, the universal bound is

    C_k ≤ 1/(1−t^d+t^k),   t=(d/k)^(1/(k−d)).

This bound **is attained**, with C_j=1 at every earlier j.
See [`duo_unit_iff`, `duo_attains`, `duo_gap`](FormalResearch/Discrete/FanDuoSharp.lean).
The inequality between the two optima is always strict. For
2→3 this is 27/23 versus about 1.2370. For d→2d (doubling),
the constrained answer is **exactly 4/3 for every d**, while
the unrestricted optimum diverges by XXVII. See
[`duo_double_iff`](FormalResearch/Discrete/FanDuoMultiple.lean).

### A positive-density realization principle

For a binary relation with at most one low row, use the low row
ratio q. Except for flat cases this is in (0,1). The same q
works for every degree. Extension and the rejected-mass floor give

    H_j > F_j(q),      H_j − H_k ≤ q^j − q^k    (2≤j≤k).

In the flat cases take q=1/2. Thus H_j−q^j is nondecreasing.
See [`duo_margin`](FormalResearch/Discrete/FanDuoShift.lean)
and [`duo_drop`](FormalResearch/Discrete/FanDuoRow.lean).
Conversely, for **every** 0<x<q<1, put

    P = (q−x)/(2q(1−x)),    α(true)=P(1−x),    β(true)=1−Pq.

Here α is the center prior and β the leaf prior. The equality
relation on these two coins has true density P∈(0,1/2), and
H_j=min(1,1−x+q^j) simultaneously at all j≥2. This is a genuine
primal/dual identity, not a row-degree relaxation. See
[`duo_coins`](FormalResearch/Discrete/FanDuoCoin.lean).

Two simultaneous consequences are stronger than pairwise bounds.

* With x=1−H_d+q^d the replacement preserves the exact price at
  the chosen pivot d, costs weakly less at every earlier j≥2
  and weakly more at every later j. The implications are at
  the level of actual feasible caps.
* Instead choose 1−H₂+q²<x<q. **One** binary equality law
  strictly increases every price at j≥2 and every ratio C_k/C_j
  at 2≤j<k. The binary comparison order has no maximal element.

See [`duo_crossing`, `duo_no_maximal`](FormalResearch/Discrete/FanDuoCrossing.lean).
Neither replacement is required to preserve density.

### Heterogeneous forests, not separate worst cases

With C_d=1 and a finite list v_i≥d of output degrees, the sharp
universal cap for their disjoint union on binary inputs is

    max_{0≤q≤1}  1/∏_i (1−q^d+q^(v_i)).

It is attained on one equality table, by taking x=q^d. The
optimization uses **one common q**; multiplying separately
optimized losses is generally wrong. For instance v=(2d,3d)
would require q^d=1/2 and q^d=1/√3 simultaneously. See
[`profile_tariff`](FormalResearch/Discrete/FanDuoProfile.lean),
[`duo_forest_iff`](FormalResearch/Discrete/FanDuoForest.lean) and
[`duo_forest_attained`](FormalResearch/Discrete/FanDuoDilation.lean).

For v_i=d r_i and arbitrary r_i≥2, substitution y=q^d shows
that this **equals the ordinary unrestricted universal price of
the undilated profile (r_i), over all finite alphabets**.
In fact one genuine binary equality table at positive density
realizes the entire cap predicate for that unrestricted problem:
[`duo_dilation_iff`, `duo_universal_attained`](FormalResearch/Discrete/FanDuoDilation.lean).
This is an identity of optimal costs between different problems,
not a binary reduction for unrestricted degree jumps on large
alphabets.

### Checks and recovery

`python3 -B scripts/check_duo.py --lp` checked 2,024 rational
polynomial probes, 16,192 calibrations and 2,024 joint products;
1,344 single-star and 12 joint forest LPs used 132,364 active
cylinder constraints, checking 672 contrasts and 672 crossings.
The LPs enumerate fitting assignments and use no factorization of
their probabilities. The rational and numerical checks are separate
controls. The 14 proof modules from FanDuoRow to FanDuoCrossing
passed the pinned `lake build` (3,061 cached and built jobs),
`lake env lean FormalResearch/Audit.lean` (1,977 named checks;
only propext, Classical.choice and Quot.sound),
`lake env leanchecker --fresh FormalResearch`,
`python3 scripts/check_imports.py`, proof-token scan and the
controls above. No priority claim.

## Pointwise path budgets XXIX: the full binary region and a sharp support threshold

Continuation of `d512009bfbee4bb66af18e7777ac3887f5175f9a`. We ask which *entire sequences* of
simultaneous cylinder prices can occur on two letters, and how
many degrees a fixed Boolean support can reproduce by changing
only its two priors. Alphabet means the shared set of possible
letters; the two part laws can differ. Priors may have zero atoms.
Throughout, 0<P<1 and H_j is the reciprocal of the optimum C_j.
A replacement need not preserve P.

### All curves and all pairs

A sequence on j≥2 occurs on some alphabet of at most two letters
**iff** it is identically one, or

    H_j = min(1, a+b q^j),
    0<a<1, 0<b≤1, 1−a<q<1,
    b<1 implies a+b>1 and (1−a)(a+b)=b q.

See [`joint_trace_iff`, `joint_supports_iff`](FormalResearch/Discrete/FanJointTrace.lean).
A nonconstant curve has one low row. Its accepted set and the
high row's are complementary unless the high row is full.
In the first case relabel to equality and use the exact dedicated
bill. In the second the rejection floor matches the same bill:

    a=min(1,α_high/P), b=min(1,α_low/P), q=β(low neighborhood)/P.

In particular b<1 forces a full row. Conversely all b=1 shapes
come from equality by XXVIII; the b<1 shapes come from OR. The
full-row case with b=1 additionally requires q≤1−a². See
[`joint_shape`](FormalResearch/Discrete/FanJointCurve.lean),
[`joint_flags`](FormalResearch/Discrete/FanJointFlags.lean) and
[`joint_or_curve`](FormalResearch/Discrete/FanJointBinary.lean).

At just **two** specified degrees 2≤d<k, the exact feasible
region of s=H_d, t=H_k is even simpler: (1,1), or

    ∃ z∈(0,1),    1−z+z^d < s ≤ 1,    s−t = z^d−z^k.

Equality alone realizes every pair, preserving both cap predicates
for every real threshold. This does not just preserve a ratio or
bound one price by another. See
[`joint_prices_iff`, `joint_replacement`](FormalResearch/Discrete/FanJointExact.lean).
To remove b from a nontrivial observed pair take z≤q with
z^d−z^k=s−t. The strict increase of
(z^d−z^k)/(z−z^d) ensures 1−z+z^d<s; see
[`joint_odds`](FormalResearch/Discrete/FanJointOdds.lean) and
[`joint_replace`](FormalResearch/Discrete/FanJointRegion.lean).

### Three tests suffice to identify, and defeat one fixed support

For any d<k<m, once H_d<1, the ratio of the two consecutive
*drops* equals (q^k−q^m)/(q^d−q^k), strictly increasing even for
unequal gaps. Three such readings determine the cap predicates
at **all** earlier and later degrees ≥2, including the initial
unit plateau. See [`joint_three`](FormalResearch/Discrete/FanJointDecode.lean).
The nonunit hypothesis matters: XXVIII can place the first failure
after an arbitrarily long prescribed plateau.

For any finite set S of degrees ≥2, one fixed binary support
can realize all binary inputs' prices on S **iff |S|≤2**.
Equivalently it must work simultaneously for all disjoint star
forests using only S as their branching degrees. The prior can
depend on the input but cannot change between tests. For |S|≥3,
the minimum alphabet size of a fixed support is **exactly three**:
one full row and otherwise the diagonal contains both binary
supports. This construction uses zero prior mass on unused
letters; it is not a full-support-prior theorem.
See [`joint_families_iff`](FormalResearch/Discrete/FanJointSharp.lean)
and [`joint_ternary`, `joint_optimal_support`](FormalResearch/Discrete/FanJointTernary.lean).

Two test curves suffice for the negative result:
(a,b,q)=(2/3,2/3,2/3) and (5/7,1,1/2). Both are unclipped
already at degree 2. The first requires a full row; the second
violates q≤1−a². The obstruction is **robust**: for any three
distinct degrees ≥2 there is ε>0 such that every binary support
misses some binary input by a factor >1+ε at some tested degree,
no matter how its priors are chosen. Use the two closed supersets
b=1 and {q≤1−a² or (1−a)(a+b)=bq} in the compact parameter cube.
Vanishing density cannot close the gap. See
[`joint_closed_decode`](FormalResearch/Discrete/FanJointClosure.lean)
and [`joint_robust`](FormalResearch/Discrete/FanJointRobust.lean).
No uniform ε across different triples is asserted.

### Checks and recovery

`python3 -B scripts/check_joint.py --lp` checked 3,630 rational
binary inputs (1,084 nonflat by degree 14), 11,060 triple
recoveries, 170 bracketed equality replacements and 666 binary
plus 108 ternary LPs with 59,406 pins. A separate exact rational
interval check gives a nonoptimized 1/20,000 separation in
retention for 2,3,4; the formal general result asserts a positive
gap, not this particular constant. Tests are independent controls.
The 16 proof modules from FanJointSupport to FanJointRobust passed
the pinned `lake build` (3,077 cached and built jobs),
`lake env lean FormalResearch/Audit.lean` (2,035 named checks;
only propext, Classical.choice and Quot.sound),
`lake env leanchecker --fresh FormalResearch`,
`python3 scripts/check_imports.py`, proof-token scan and the controls
above. The initial text scan caught an ordinary English verb in
a module title; the title was changed and the entire check repeated.
No priority claim.

## Pointwise path budgets XXX: bounded degree multipliers on uniform squares

Continuation of `d130edda6fb89856e8be7681b44913e3fa5895f1`. Instead of fixing either degree, fix the
*allowed relative increase* k/d>1, written with integers 2≤d<k.
With n≥2 letters, uniform independent part priors and 0<P<1, let

    B(n;d,k) = max C_K(R)/C_D(R)

over all n×n Boolean relations R and integers 2≤D<K with dK≤kD.
Both prices use the same R. The maximum **is attained**, despite
the unbounded degree range: once any gain is known, the uniform
tail bound of XXIII cuts the search down to a finite set. See
[`coneResponses`, `cone_attained`](FormalResearch/Discrete/FanConePeak.lean).

### One formula for all rational budgets

Let m=n−1, θ=(k−d)/k and

    G = (1−θ)^(1−θ) θ^θ m^θ.

Equivalently, the positive root of k^k G^k=d^d ((k−d)m)^(k−d).
The finite estimates and uniform limit are

    max(1,G) ≤ B(n;d,k) ≤ min(1+G, n^θ),
    B(n;d,k)/G → 1 as n→∞, uniformly over every 2≤d<k.

See [`cone_power`, `cone_upper`](FormalResearch/Discrete/FanConeUpper.lean),
[`cone_finite`](FormalResearch/Discrete/FanConeFinite.lean), and
[`cone_uniform`, `cone_profile`](FormalResearch/Discrete/FanConeProfile.lean).
In particular [`cone_doubling`](FormalResearch/Discrete/FanConeTable.lean)
puts the maximum with K≤2D within one unit of √(n−1)/2.
This differs from the unrestricted-prior setting: XXVII gives
unbounded doubling amplification even at fixed n.

One fixed uniform table (one full row; every other row missing
the same column) suffices for the lower bound. For large n it
therefore approximates every competitor at every budget to within
any given factor 1+ε. The competitor’s alphabet, density and later
prior can even be arbitrary, provided the earlier mass at or above
the mean row degree is at least 1/n. In particular this holds if
every positive earlier atom is at least 1/n. See
[`cone_universal_table`, `cone_atoms`](FormalResearch/Discrete/FanConeTable.lean).
The starting and final degrees may be adjusted within the budget.
This statement concerns **ratios**, not the smaller excess over
one. It is neither a finite equality with G nor an assertion that
the displayed table always maximizes the ratio.

### Argument and controls

* Let A be the surviving earlier mass divided by P. If A≥1 the
  ratio is one. Otherwise track the optimal D-star law through K
  (XXVII). Below-mean rows with normalized degree q_i retain
  x_i q_i^(K−D), with x_i≤(α_i/P)q_i^D. Put T equal to the sum
  of those retained terms. Refilling high rows yields
  H_K≥A+(1−A)T. The scalar inequality m q^D≤G(1+m q^K) for
  0≤q≤1 gives H_D≤A(1+G)+G T. Together with H_D≤1 this proves
  the additive bound. The power estimate follows by clipping
  the effective row count. See
  [`cone_charge`](FormalResearch/Discrete/FanConeBill.lean),
  [`cone_transfer`](FormalResearch/Discrete/FanConeTransfer.lean)
  and [`cone_compare`](FormalResearch/Discrete/FanConeOpt.lean).
* When G>1 set u^k=d/((k−d)m)<1. With Q=n(n−1)/(n(n−1)+1),
  take the least j with Q^j<u^d, D=j+1, K=⌊kD/d⌋. Then
  Q^K≤u^k and Q^D≥Q²u^d. The single full row pays for the
  rounding because m(1−Q²)<1. The lower estimate survives
  clipping the initial price at one. See
  [`cone_round`](FormalResearch/Discrete/FanConeGrid.lean) and
  [`cone_hole`](FormalResearch/Discrete/FanConeHole.lean).
* For any a>0 test the unconstrained scalar comparison at
  q^k=a/m. This gives a^d m^(k−d)≤((1+a)G)^k. Fix a≥1, y>1
  and r with 2a≤y^r. For m≥(2a)^r, if r(k−d)≤k, apply the
  power estimate; otherwise the probe at a=1 gives G≥a.
  Both imply B≤y(1+1/a)G. See
  [`cone_split`](FormalResearch/Discrete/FanConeSplit.lean).
* `python3 -B scripts/check_cone.py --lp` checked 442 rational
  budgets, 240 successful rounded gains and 3,094 power probes.
  368 labelled LPs used 259,472 pins in 1,840 admissible
  comparisons, including nonuniform later priors. Two exact
  controls reject overstatements: at n=2 the one-hole gain for
  2→4 is 117/97>1 despite G=1/2; with two nonuniform priors
  the equality input of XXVIII at q=19/20, x=47/50 exceeds 2
  for 20→40. The LPs and these arithmetic tests are separate
  controls, not proof dependencies.

### Recovery

The 11 proof modules from FanConeBill through FanConeTable passed
`lake build` (3,088 cached and built jobs),
`lake env lean FormalResearch/Audit.lean` (2,069 named checks,
only propext, Classical.choice and Quot.sound), proof-token scan,
`python3 scripts/check_imports.py` and
`lake env leanchecker --fresh FormalResearch`. After an interrupted
run the build and audit were repeated. The import census found
four additional work-in-progress files, so the census was repeated
on just this checkpoint and the imported bundle freshly replayed.
No priority claim.

## Pointwise path budgets XXXI: the transition in the excess

Continuation of `dbfbca234e664c6fbf4c2102a8eed4a1b9d08648`. XXX controls the ratio uniformly;
here the observable is its **excess over one**. Keep the same B(n;d,k)
and let e=⌈d/(k−d)⌉. A single extra leaf is feasible first at
D=e when e≥2. All statements below use uniform independent priors
on n≥2 letters unless explicitly stated, with 0<P<1. The sequences
of integer budgets may vary arbitrarily with n.

### A sharp threshold despite unbounded degree choices

Put Q=n(n−1)/(n(n−1)+1) and A=(n−1)Q^e. Whenever e≥2 and

    Q^e < 1/2,    1+3n Q^e < e/n²,    2 Q^(e−1)(1+A) < 1,

the exact maximum is (1+A)/(1+A Q). The **only** maximizing
degree pair is e→e+1. All maximizing tables have exactly one full
row and one missing cell in every other row, independently of
where those missing cells lie. See
[`slice_grid`](FormalResearch/Discrete/FanSliceGrid.lean),
[`sliceRoom`](FormalResearch/Discrete/FanSliceNarrow.lean) and
[`slice_peak`](FormalResearch/Discrete/FanSlicePeak.lean).
These are sufficient finite conditions, not a claimed iff.
For a j-leaf increase one needs D≥e+(j−1)(e−1). The extra
geometric decay then outweighs the entire j-fold opportunity.
This uses XXIV’s all-pairs rigidity, not just the tail supremum.

As n→∞ the following two limits hold:

* If e/n²−log n→x∈ℝ, then **n²(B−1)→1/(1+exp x)**.
  The preceding rigidity holds eventually.
  [`slice_critical`](FormalResearch/Discrete/FanSliceCritical.lean)
* If e/(n² log n)→x with 0<x<1, then **n²(B−1)→1/x**.
  No divisibility or convergence of d,k separately is needed.
  [`slice_wide`](FormalResearch/Discrete/FanSliceWide.lean)

In both limit statements the Lean inputs include the explicit
integer inequalities (k−d)(e−1)<d≤(k−d)e and eventually e≥2;
`slice_grid` gives these grid inequalities for `sliceStart d k`.

### How the second limit avoids integer rounding

The power bound gives e(B−1)≤B log n, hence
n²(B−1)≤1/[e/(n² log n)−1/n²] when the denominator is positive.
For the reverse estimate, fix x<β<1 and let b=⌊β n⌋. Take every
cell of b complete columns and add a single cell in a new column.
For 1≤b≤n−2 the *exact* inverse price for all j≥2 is

    H_j = min(1, n/(nb+1) + (nb/(nb+1))^j).

This is [`slice_table`](FormalResearch/Discrete/FanSliceTable.lean).
The base n/(nb+1) is the high center’s bill; all other centers use
the same low support. More generally with independent arbitrary
priors and all row masses in {b,c}, b<P<c, let a be the earlier
mass of high rows. Then

    min(1,a/P+min(1,(1−a)/P)(b/P)^j) ≤ H_j
      ≤ min(1,a/P+((1−a)/P)(b/P)^j).

The lower formula is exact if all low rows have the same support
or if 1−a≤P. In the first condition it suffices that one low row
contains all low neighborhoods. This is a two-row-*mass* result,
not a restriction on alphabet size. Pair all above- and below-mean
rows in the required proportions, apply the same two-row budget to
each balanced pair, and sum the resulting laws. For aligned lows use
a high-center test and one common leaf event as a matching cover.
See [`slice_prepaid`](FormalResearch/Discrete/FanSliceOffer.lean),
[`slice_cover`](FormalResearch/Discrete/FanSliceCover.lean) and
[`slice_bounds`, `slice_exact`](FormalResearch/Discrete/FanSliceExact.lean).

For the rectangular example, q=nb/(nb+1) satisfies
−e log q/log n→x/β∈(0,1). Thus q^e→0 but n q^e→∞, and already
e→e+1 gives scaled excess tending to 1/β. Let β decrease to x.
No varying choice of β inside a pointwise limit is needed. See
[`slice_log_load`](FormalResearch/Discrete/FanSliceScale.lean),
[`slice_power_load`](FormalResearch/Discrete/FanSliceLoad.lean),
[`slice_gain_limit`](FormalResearch/Discrete/FanSliceGain.lean)
and [`slice_test_limit`](FormalResearch/Discrete/FanSliceWitness.lean).

### Checks and recovery

`python3 -B scripts/check_slice.py --lp` checked 63 narrow
budgets and 1,701 exact comparisons; 570 labelled LPs with
183,402 pins checked 414 required equalities, nine rectangular
instances, and 14 strict improvements over the aligned lower
bound. Its 28 limit diagnostics use 500-digit arithmetic:
the first binary-floating version lost the sub-roundoff differences,
so these controls were rerun at higher precision. Tests are separate
from the formal proofs. The 13 new modules from FanSliceOffer to
FanSliceWide passed the pinned `lake build` (3,101 cached and
built jobs), `lake env lean FormalResearch/Audit.lean` (2,103 named
checks, only propext, Classical.choice and Quot.sound), proof-token
scan, `python3 scripts/check_imports.py` and
`lake env leanchecker --fresh FormalResearch`. No priority claim.

## Pointwise path budgets XXXII: a staircase and a seven-letter obstruction

Continuation of `0c7105b4ca754aafcb194f98696c433a9902bc39`, under the same hypotheses, notation and
degree convention as XXX–XXXI. Let J be the supremum under the same
budget as B, but restricted to the row-size profile of one full row
and n−1 rows each missing a single cell. It is identical for **all**
placements of the missing cells: see
[`rung_realize`](FormalResearch/Discrete/FanRungPeak.lean).

### A strict finite separation

At n=7, k/d=56/55, **every** admissible comparison on this profile
gives less than 1243/1225, but five complete columns plus one cell
at 55→56 gives more. Thus no maximizer has this row profile.
For gap h the earliest permissible start is 55h. Removing the
upper clip from both width bills can only increase their ratio;
the unclipped ratio decreases with the starting degree.
The bounds for h=1, h=2 and all h≥3 respectively are

    (1+6Q^55)/(1+6Q^56), (1+6Q^110)/(1+6Q^112), 1+18Q^165(1−Q),

where Q=42/43. The witness has ratio
(7/36+(35/36)^55)/(7/36+(35/36)^56). The strict comparisons
and the entire infinite tail are certified, not a search cutoff.
See [`rung_bound`, `rung_order`, `rung_long`](FormalResearch/Discrete/FanRungBound.lean)
and [`rung_seven`, `rung_seven_excludes`](FormalResearch/Discrete/FanRungSeven.lean).
This does not identify the seven-letter maximum or claim minimality of seven.

### The exact asymptotic loss

* If e/(n² log n)→x∈(0,1) with j<1/x<j+1, j a positive
  integer, then n²(J−1)→j whereas n²(B−1)→1/x. Thus
  n²(B−J)→1/x−j>0, and the profile fails to maximize
  eventually. [`rung_law`, `rung_loss`](FormalResearch/Discrete/FanRungLaw.lean)
* If j≥2 is a fixed integer and je/n²−log n→y∈ℝ, then
  n²(J−1)→max(j−1, j/(1+exp y)), while n²(B−1)→j.
  The gap is positive throughout this moving window.
  [`rung_transition`, `rung_edge_loss`](FormalResearch/Discrete/FanRungTransition.lean)

The key distinction is integer rounding of the *increment*. Short
increments h≤j have excess at most (1−Q^j)/Q^j. Longer increments
require D≥h(e−1), and h Q^(h(e−1)) decreases once 2Q^(e−1)≤1.
At nonintegral reciprocal scale, the latter tail becomes negligible,
and D=ej, K=D+j reaches the former bound asymptotically.
At integral reciprocal scale, isolate the j-th increment: starts
j(e−1) and je differ by a bounded shift, so they have the same
discounted limit, competing with the undiscounted (j−1)-st increment.
See [load limits](FormalResearch/Discrete/FanRungScale.lean),
[lower and upper controls](FormalResearch/Discrete/FanRungLoad.lean),
[window limits](FormalResearch/Discrete/FanRungWindow.lean) and
[three-way split](FormalResearch/Discrete/FanRungEdge.lean).
The adjustable-column law of XXXI has no such staircase.

### Checks and recovery

`python3 -B scripts/check_rung.py` confirmed the rational witness,
1,120 exact comparisons (158 with active clipping), 1,904 tail
bounds and 36 separate 500-digit diagnostics. These controls are
not proof dependencies. The nine new FanRung modules passed the
pinned `lake build` (3,110 cached and built jobs),
`lake env lean FormalResearch/Audit.lean` (2,134 named checks, only
propext, Classical.choice and Quot.sound), proof-token scan,
`python3 -B scripts/check_imports.py` and
`lake env leanchecker --fresh FormalResearch`. No priority claim.

## Pointwise path budgets XXXIII: one relative estimate for the entire excess

Continuation of `d9f5718a4ef8c73cff03b60d8e05d9886ab24a68`. As in XXX, let B=B(n;d,k) be the maximum
of C_K/C_D on uniform n×n Boolean tables of density strictly between
zero and one, over all 2≤D<K with dK≤kD. Put

    θ=(k−d)/k,    G=(1−θ)^(1−θ) θ^θ (n−1)^θ,
    e=⌈d/(k−d)⌉,   Q=n(n−1)/(n(n−1)+1),   A=(n−1)Q^e.

Then

    B−1 ∼ G · max(1/n², 1−exp(−log n/e)) · A/(1+A)

as n→∞, **uniformly over all integers 2≤d<k**. In particular the
ratio tends to one even if B−1 is smaller than every inverse power
of n. [`sweepModel`, `sweep_profile`](FormalResearch/Discrete/FanSweepProfile.lean)
give the positive comparison and sequential law;
[`sweep_uniform`](FormalResearch/Discrete/FanSweepUniform.lean)
gives one alphabet threshold for every d,k, for each prescribed
positive relative tolerance. The threshold need not be effective.
Neither B/G→1 alone nor the one-hole law alone gives this: the former
loses all relative information near one; XXXII disproves the latter.

### Proof map

Work with F=1−1/B and multiply back by B/G only at the end.
Set u=log n/e, a=n²u, S=1−exp(−u). The power bound gives F≤S.
For D=eh≥2 and gap h≥1, one-hole tables give

    F ≥ (1−Q^h)/(1+1/A_D),    A_D=(n−1)Q^D,

provided Q^D<1/2. For h=1 this is equality under the explicit
`sliceRoom` inequalities of XXXI. See
[`sweep_upper`](FormalResearch/Discrete/FanSweepDefine.lean),
[`sweep_witness`, `sweep_exact`](FormalResearch/Discrete/FanSweepTest.lean)
and [complementary exponential estimates](FormalResearch/Discrete/FanSweepCap.lean).

* If a→∞, choose h=⌊βa⌋ with 0<β<1 fixed. Then
  D/(n² log n)→β, Q^D→0, A_D→∞ and also A→∞.
  For every 0<γ<β, eventually h/n²≥γu, so
  1−Q^h≥1−exp(−γu)≥γS by concavity. Thus F/S→1, with no
  restriction on u tending to zero, a finite value, or infinity.
  See [placement](FormalResearch/Discrete/FanSweepPlace.lean) and
  [`sweep_large`](FormalResearch/Discrete/FanSweepLarge.lean).
* If a→x>1 finite, e/(n² log n)→1/x and we need the **global**
  law of XXXI, not a one-hole comparison. It gives n²(B−1)→x
  and B→1; also n²S→x and A→∞. See
  [`sweep_middle`](FormalResearch/Discrete/FanSweepMiddle.lean).
* If a→x≤1, e/n²→∞ and Q^e→0. Fix δ>0. Eventually whenever
  A≤1/δ, `sliceRoom` holds, so F(1+1/A)=1−Q. For larger A,
  use the first one-hole test below and S above. In either case

      1−Q ≤ F(1+1/A) ≤ max(1−Q,(1+δ)S).

  After multiplication by n² and then letting δ tend to zero,
  the middle expression tends to one. Crucially A itself does
  not have to converge or be bounded away from zero. See
  [late starts](FormalResearch/Discrete/FanSweepLate.lean),
  [`sweep_pin`](FormalResearch/Discrete/FanSweepPin.lean) and
  [`sweep_small`](FormalResearch/Discrete/FanSweepSmall.lean).
* Every subsequence either has a bounded subsequence with a finite
  limit of a, or a diverges. [`sweep_normalized`](FormalResearch/Discrete/FanSweepCombine.lean)
  combines the cases.

### The exponential shortcut fails at cubic starts

If e/n³→x>0 finite, then the sharp law is

    (B−1) / (exp(−e/n²)/n) → exp(−x),

**not** one. Indeed n(n²(−log Q)−1)→1 by the two tangent bounds
on log Q. Hence Q^e/exp(−e/n²)→exp(−x), while the load tends to
zero and the maximizing table and pair are eventually exactly those
of XXXI. See [`sweep_log_second`, `sweep_power_drift`](FormalResearch/Discrete/FanSweepDrift.lean)
and [`sweep_cubic_load`, `sweep_cubic`](FormalResearch/Discrete/FanSweepCubic.lean).

### Checks and recovery

`python3 -B scripts/check_sweep.py` ran 416 exact power bounds,
257 untruncated identities, 33 moving-scale diagnostics and nine
cubic-drift tests. These separate controls use 500-digit arithmetic
and cancel the shared exponential before evaluating extremely small
ratios. The 14 new FanSweep modules passed the pinned `lake build`
(3,124 cached and built jobs), `lake env lean FormalResearch/Audit.lean`
(2,162 named checks, only propext, Classical.choice and Quot.sound),
proof-token scan, `python3 -B scripts/check_imports.py` and
`lake env leanchecker --fresh FormalResearch`. No priority claim.

## Pointwise path budgets XXXIV: width bands, not the number of exceptional rows

This answers the unrestricted necessity question left open in
[Section III](#pointwise-path-budgets-iii-one-sided-classification-and-bicliques).
It extends [the same draft](https://github.com/mingulov/formal-research/commit/9a13605a56053f395c00aefd1741472d8b51b9d5).
The law and path prices are unchanged. A single sampler must pay
for every pin, and **all components use the same edge density** P.

### The classification

Suppose any two nonempty parent sets are equal or disjoint. Thus
the active pattern is a disjoint union of complete bipartite graphs
K_{s,d}, with s earlier vertices and d later rows. This description
ignores edge repetitions and allows arbitrary isolates. Assume d≤D
for one finite D, with **no** upper bound on s.

For the components with d≥2, let B be the maximum number of widths s
in any interval [W,2W), W≥1. Equal widths count with multiplicity;
each component counts once. Set B=0 when there are no such components.

* [`band_iff`](FormalResearch/Discrete/FanBandClass.lean): a family
  has a uniform finite C **iff** B is uniformly bounded. In fact

      (2048/2047)^B ≤ C_opt ≤ exp(8DB).

  The upper endpoint is feasible; every feasible factor satisfies
  the lower bound. Thus log C_opt has order B at fixed D.
* For D=2 the better [upper endpoint](FormalResearch/Discrete/FanBandPair.lean)
  is **4^B**. In particular, take one K_{s,2} at each of the widths
  2,4,…,2^n. The number of exceptional rows is exactly 2n and every
  earlier degree equals two, yet **C=4 works for all n**. See
  [the explicit pattern](FormalResearch/Discrete/FanBandComb.lean)
  and `unbounded_core`. This is not a claim that 4 is best.
  In contrast, n copies at any single width force exponential loss,
  even when the common width itself tends to infinity.

The hypothesis on earlier degrees is for sufficiency. The stated
lower bound only requires the indicated disjoint rectangles to
have their actual later degrees s. Nothing is inferred about
sufficiency of this width statistic for overlapping components.

### One price simultaneously over many scales

For 0<P<1, put x=s(1−P). On K_{s,d}, 2≤d≤D, a simultaneous
cylinder factor exp(2D min(x,1/x)) suffices. For P≥1/2, clipping
gives P^(−s(d−1)), and −log P≤2(1−P). For smaller P, x≥1/2
and the unconditional star bound L_d≤d suffices in place of
this dense estimate. For x≥1 we have s≥2 and the two-weight
sampler from Section V has cap 1/(1−δ). Its excess is at most
(d−1)/x, since x≤−(d−1)log δ and −δ log δ≤1−δ.
This uses the actual sampler, not attainment of an infimum;
see [`band_rectangle`](FormalResearch/Discrete/FanBandPrice.lean).

Cut independent copies along the disjoint components. The cylinder
charges multiply even on pins crossing components, and d=1 costs
nothing. See [the decomposition](FormalResearch/Discrete/FanBandSheet.lean)
and [`sheet_product`](FormalResearch/Discrete/FanBandUpper.lean).
On the x≤1 side, remove all entries greater than half the maximum
and repeat. At most B are removed each time, giving a sum ≤2B.
Apply the same argument to the reciprocal on the other side.
This proves [`band_weight`](FormalResearch/Discrete/FanBandWeight.lean)
and the first bound. Density one itself costs one.

For D=2, colour the widths using B colours so that consecutive
widths of one colour at least double. In increasing order,
widths strictly greater than half the current width are the only
possible conflicts. For y=P^s put

    F(y) = 1+2y                 if 0 ≤ y ≤ 1/4,
           4(1+2y²)/3           if 1/4 < y ≤ 1/2,
           4y                   if 1/2 < y ≤ 1.

This is increasing from 1 to 4. For s≥2 the smaller of 1/y,
4/3 and 1/(1−y) suffices and is at most F(y)/F(y²). At s=1
replace the numerator by 4 and use only the first two bounds.
Products now telescope along each colour. See
[the potential](FormalResearch/Discrete/FanBandPotential.lean)
and [the colouring and product](FormalResearch/Discrete/FanBandColour.lean).

### A lower obstruction even without disjointness

In **any** ordered pattern take m complete subrectangles (Lᵢ,Hᵢ).
For positive integers W,K require:

1. Every later row in these rectangles has at most 2W actual parents.
2. For each subcollection of t rectangles their earlier union has
   size ≥Wt/K and their later union has size ≥2t.

Then every feasible C for all targets satisfies

    C ≥ (1−1/(2048K²))^(−m).

Use Boolean OR at P=1−1/(8W), later true probability β=1/(64K),
earlier true probability α=(P−β)/(1−β). Each rectangle forces
all its earlier values true or all its later values true.
Charging the **unions** of the chosen pins works even when the
rectangles overlap. The per-choice costs are at most 1−4β² and
2β² respectively: (α/P)^W ≤ 1−β/16 ≤ (1−4β²)^K by Bernoulli,
and P^(2W)≥3/4. Summing the cover gives the claim with no
independence assumption on the tested law. Take K=1 for any
one band of disjoint components. See
[`BandPackets`](FormalResearch/Discrete/FanBandPackets.lean),
[`band_cover`](FormalResearch/Discrete/FanBandCover.lean)
and [`band_lower`](FormalResearch/Discrete/FanBandTest.lean).

### Checks and recovery

`python3 -B scripts/check_band.py` checks 682 ordered patterns
through 3 by 3 (234 parallel), 8,008 multisets of widths, 2,142
exact pair bounds and 1,840 packet inequalities. A separate
nonparallel case has four distinct rows, overlapping earlier
packets and 233 satisfying assignments covered by four pins.

Twelve modules passed the pinned `lake build` (3,136 jobs),
`lake env lean FormalResearch/Audit.lean` (2,214 named checks;
only propext, Classical.choice and Quot.sound), proof-token scan,
`python3 -B scripts/check_imports.py` and
`lake env leanchecker --fresh FormalResearch`. No priority claim.

## Pointwise path budgets XXXV: the exact cost of adding one incidence

The [preceding result](https://github.com/mingulov/formal-research/commit/feefece6775c47232ce551511c625e4211b03dab)
shows that a bounded number of exceptional rows is not necessary
when later degrees are unrestricted. It is **not sufficient either**.
In fact adding one incidence can incur the entire star loss, with only
two later rows, one fork and maximum earlier degree two.

### Exact theorem

Let s≥2, with active earlier vertices X and s−1 others. The later
vertex A sees only X. The later vertex B sees all s earlier vertices.
Repeated edge labels and arbitrary isolated slots are allowed. Put

    u = s^(−1/(s−1)),    R_s = 1−u+u^s,    L_s = 1/R_s.

* [`brush_exact`](FormalResearch/Discrete/FanBridgeExact.lean):
  the universal simultaneous cylinder factor C is feasible **iff**
  C≥L_s. This quantifies over every positive-density relation with any
  pair of finite priors. No product or conditional independence
  assumption is imposed on the witnessing law.
* `one_incidence`, `incidence_asymptotic` in the same module:
  removing only X→B drops the least factor to 1. With the incidence,
  the optimum is asymptotic to **s/log s**. The two patterns are given
  on the same slot set with an explicit edge deletion in
  [`FanBridgeShape`](FormalResearch/Discrete/FanBridgeShape.lean).
* [`bridge_lower`](FormalResearch/Discrete/FanBridgeLower.lean)
  applies more generally: if a singleton later row belongs to a
  connected component containing at least s earlier sites, the
  universal factor is at least L_s. No restriction on the rest of
  the pattern is needed.

### Sharp obstruction and the two samplers

Use equality on two letters, with earlier true probability Pu and
later false probability P(1−u)/(1−2Pu), for sufficiently small P>0.
The edge density is exactly P. Any fit either sets the singleton
false or sets all s connected earlier vertices true. The two pins
force 1≤C[(1−u)/(1−2Pu)+u^s]. Send P to zero. This also explains
why the component size, rather than just the number of forks, matters.

For the upper bound let r(x) be the mass of columns accepting x and
D(y) the mass of earlier letters accepted by y. P is their common
mean. Use the independent prior restricted to all incidences, with the
following multiplier evaluated at the central edge X=x, B=y:

    P^(s−1) ≥ R_s:   1
    P^(s−1) ≤ R_s:   1 / [P max(P^s,r(x)) max(P,D(y))^(s−1)].

Normalize once, not separately per pin. Isolates retain their priors.
At P=1 the prior already works.

* In the [dense regime](FormalResearch/Discrete/FanBridgeDense.lean)
  the [tree moment](FormalResearch/Discrete/FanBridgeTree.lean)
  dominates P^(s+1). On a positive-mass central edge use
  (r/P)(D/P)^(s−1) ≥ s+1−P/r−(s−1)P/D by the logarithm and exponential
  tangents, then sum. A single pin of unit price leaves an untouched
  edge; two or more units are paid outright since P²R_s≤P^(s+1).
* In the other regime set κ=min(1,r/P^s), ψ=min(1,(D/P)^(s−1)),
  m=E(D/P−1)₊ and K=E κ. The total unnormalized mass is
  W=E[1_edge κψ]/P. Put Δ=E[(1−κ)r]/P. Then

      W+Δ ≥ m+(1−m)^s ≥ R_s,
      Δ ≤ R_s(1−K),    Δ ≤ E_s := P^(s−1)/(4 Σ_{i=0}^{s−1} P^i).

  Indeed κψ+1−κ≥ψ. The column average of Dψ/P is
  m+E[min(1,D/P)^s]. The row estimates follow from
  (1−κ)r≤P^s(1−κ) and 4(1−P^s)(1−κ)r≤P^s(1−r).
  The [scalar buffer](FormalResearch/Discrete/FanBridgeBuffer.lean)
  gives E_s≤R_s min(1−P,P−P^s) and
  R_s(1−Pm)+E_s≤m+(1−m)^s. For s≥3 the latter uses a second
  tangent at (1−u)/2; s=2 has a separate square estimate.
  Thus [the same W/R_s](FormalResearch/Discrete/FanBridgeReserve.lean)
  pays all of W, P, 1−P+P^s, 1−Pm and K.
* [`brush_build`](FormalResearch/Discrete/FanBridgeOffer.lean)
  reduces all pins, including mixed ones, to four central projections
  with t∈{0,1} singleton pins and k≤s−1 other earlier pins. After
  the leaf prices and a factor P, the remaining integrand is bounded
  by 1_edge times

      [P^t r^(1−t) / max(P^s,r)] [P^k D^(s−1−k) / max(P,D)^(s−1)].

  The second bracket g is at most one. For k>0, gD≤P and
  g≤1−P(D/P−1)₊; for k=0, g≤min(1,D/P). With B pinned, the
  first bracket times P^(s−1) is at most one, and for t=1 at most
  1−r+P^s. With B free and t=1, integrating the edge at fixed X
  instead gives a bound Pκ. See the
  [central](FormalResearch/Discrete/FanBridgeCentral.lean) and
  [remaining](FormalResearch/Discrete/FanBridgeSparse.lean) bounds.
  Zero-mass atoms never require a conditional division by zero.

### Checks and recovery

`python3 -B scripts/check_bridge.py` enumerates s=2,3,4, every
nonempty two-by-two table and 49 prior pairs per table, skipping
density zero. Exact comparison after clearing the radical checks
869 dense and 1,072 tilted instances, 205,679 positive sampler
cylinders. On the designated negative controls, pure conditioning
misses the claimed constant seven times; removing the row clipping
threshold misses it sixteen times. These are sampler failures, not
impossibility claims about the corresponding instances.

Twenty modules passed the pinned `lake build` (3,156 jobs),
`lake env lean FormalResearch/Audit.lean` (2,308 named checks;
only propext, Classical.choice and Quot.sound), proof-token scan,
`python3 -B scripts/check_imports.py` and
`lake env leanchecker --fresh FormalResearch`. No priority claim.

## Pointwise path budgets XXXVI: classifying two exceptional rows

Continuation of [the single-incidence theorem](https://github.com/mingulov/formal-research/commit/521c263e2bb3422759baeb6eba659623c36a8e99).
There is a strict base-two growth threshold even when the overlap
consists of just one vertex. The general criterion accounts for
overlaps of unbounded size.

### Criterion and examples

Consider any family of patterns with **at most two exceptional later
rows**. As in Section III, a row is exceptional if it touches an
earlier site occurring in at least two different rows. All other
nonempty rows are disjoint reverse stars; their sizes and number are
unrestricted. Isolates, edge repetitions, arbitrary finite priors,
zero-mass atoms and arbitrary positive-density relations are allowed.

If exceptional rows exist, write a≤b for their numbers of distinct
earlier neighbours and t≥1 for the number shared. For 0<δ<1 put

    x = δ^(1/t),    Q = 1/(2−x).

[`overlap_iff`](FormalResearch/Discrete/FanOverlapFamily.lean):
a single finite factor C works throughout the family **iff** there
are constants 0<δ<1 and K≥1 such that for every such pair

    (b/t) Q^(a−t) ≤ K.                                   (1)

The constants do not depend on the pattern. The Lean definition
[`overlapGauge`](FormalResearch/Discrete/FanOverlapPivot.lean)
specifies the positive root and reciprocal by equations. The result
applies in particular when t=a and the smaller row is nested in
the larger one. There b/a must be bounded, and that suffices.

* [`single_fork_iff`](FormalResearch/Discrete/FanOverlapOne.lean):
  if in addition there is at most one branching earlier site, t=1
  whenever relevant. The criterion becomes b≤K r^(a−1) for some
  **fixed 1<r<2**.
* [`hinge_iff`](FormalResearch/Discrete/FanOverlapHingeClass.lean)
  realizes this as an actual one-incidence question. Take m private
  earlier sites at one row and n at the other, plus one common site.
  [Deleting just one incidence](FormalResearch/Discrete/FanOverlapHinge.lean)
  restores factor 1. For n=f(m)≥m the factors before deletion are
  uniformly bounded iff f(m)+1≤K r^m as above.
* [`hinge_exponential`, `hinge_polynomial`](FormalResearch/Discrete/FanOverlapWindow.lean):
  m=2k, n=3^k permits a fixed C. By contrast, for **every** fixed
  natural d, m and n=⌊2^m/m^d⌋ defeat every fixed C for all sufficiently
  large m. Dividing the critical exponential by a polynomial does
  not suffice.

### Three letters force the scale

The [necessary bound](FormalResearch/Discrete/FanOverlapLower.lean)
holds for any overlapping pair even if the rest of the pattern is
arbitrary. For a feasible C≥1 take δ=1/(16C). Set the relation
density P=Q. A high column has probability β=δ P^a and degree
H=L+δ/t; the remaining low column has degree L=P−βδ/t.
Use three earlier letters: low only, high only and shared, with
masses 1−H, 1−L and L+H−1. The [probability checks](FormalResearch/Discrete/FanOverlapLetters.lean)
include H≤1 and ((L+H−1)/P)^t≤3δ. For the latter, the base exceeds x
by at most 2δ/t and the t-th power is t-Lipschitz on [0,1].

Every fit has the smaller row high, the larger row low, or all
t common sites shared. In the second case all b neighbours must
accept low. The [three-event cover](FormalResearch/Discrete/FanOverlapTest.lean)
and the cylinder constraints therefore yield

    1 ≤ C [4δ + (1−δ² P^a/(tP))^b].

Use (1−z)^b≤1/(1+bz) and P^t≥x^t=δ. This gives (1) with
K=max(1,2C/δ³), independently of the ambient pattern.

### Two sampling orders prove sufficiency

Now let P be the actual relation density, set θ=δ/4 and let D(y)
be the acceptance mass of column y. A width-j column is good when
D(y)≥P(1−θ/j); let G_j denote these columns. For 1≤k≤j,

    M(j,k) := E[1_{G_j} D^k] ≥ (θ k/j) P^k.

Indeed the tangent at P has mean P^k; off G_j it is at most
(1−θ k/j)P^k. This [truncated moment](FormalResearch/Discrete/FanOverlapMoment.lean)
is needed at k=t as well as k=j.

1. **P≤Q.** For t iid shared earlier sites X let F(X) be the mass
   of columns in G_b accepting every site. Its mean is M(b,t),
   at least (θ/K)P^a by (1). Tilt by F, discarding F<(θ/(2K))P^a.
   This retains at least half the moment. Pinning k shared sites
   leaves a mean at most M(b,t−k) (the same definition includes k=t).
   By Bernoulli, P^k M(b,t−k)≤2 M(b,t). Next draw both columns
   independently from the common good set. Each conditional pin
   costs at most (2K/θ)P^(−a), which also suffices for width b.
   See [`overlap_low_sampler`](FormalResearch/Discrete/FanOverlapLow.lean).
2. **P≥Q.** Draw the columns first, independently restricted to G_a
   and G_b. The moment bound guarantees mass at least θP^j in G_j.
   Their common earlier neighbourhood has mass at least
   P(x−2θ/t)≥Px(1−1/(2t)). Draw all t shared sites independently
   there. Pinning any k≤t costs at most (2/δ)P^(−k).
   See [`overlap_pair_price`](FormalResearch/Discrete/FanOverlapIntersect.lean)
   and [`overlap_high_sampler`](FormalResearch/Discrete/FanOverlapHigh.lean).

In both cases the two sets of private earlier sites are filled from
the appropriate column neighbourhoods. Each private set costs at most
2 beyond the path prices, again by Bernoulli.
[`overlap_build`](FormalResearch/Discrete/FanOverlapBuild.lean)
transfers the shared law to all pins simultaneously;
[`overlap_upper`](FormalResearch/Discrete/FanOverlapUpper.lean)
combines the regimes. A valid common factor is the maximum of
1, 16(2K/θ)² and 8/(δθ²). These numerical constants need not be
optimal. No sufficiency claim is made for more exceptional rows.

### Checks and recovery

`python3 -B scripts/check_overlap.py` directly forms each joint law
and compares all positive cylinders for 13 shapes, 15 nonempty
two-by-two tables and 25 prior pairs (skipping density zero).
It checks 2,145 high-density and 1,898 low-density instances,
403,557 positive cylinders, 196 ternary controls and a finite
one-incidence obstruction to C=7 at m=4,096 and n=⌊2^m/m⁴⌋.
The finite obstruction uses the reciprocal estimate, not a giant
enumeration. No floating-point thresholds are used.

Twenty-eight modules passed the pinned `lake build` (3,184 jobs),
`lake env lean FormalResearch/Audit.lean` (2,413 named checks;
only propext, Classical.choice and Quot.sound), proof-token scan,
`python3 -B scripts/check_imports.py` and
`lake env leanchecker --fresh FormalResearch`. No priority claim.

## Pointwise path budgets XXXVII: a strict hierarchy of row restrictions

Continuation of [the two-row classification](https://github.com/mingulov/formal-research/commit/0d07a494cee6c6229584e1f351ac3d61fd4dd185).
No fixed number of rows per test suffices to detect boundedness.
This is a statement about **uniformity over a family**, not the
absence of a finite factor for an individual finite pattern.

### The hierarchy

Take three identical later rows with the same 3s earlier neighbours.
A fourth row, of width 7^s+1, has just **one** earlier neighbour in common
with that set. All other neighbours of the fourth row are private.

* [`cluster_four`](FormalResearch/Discrete/FanClusterFour.lean):
  every restriction omitting at least one of these four rows has a
  common finite factor, over all s≥1. Yet the full family defeats
  **every** fixed factor for all sufficiently large s, even testing
  only relation density 1/3. The numbers come from 27/4 < 7 < 8.
* [`cluster_hierarchy`, `cluster_no_finite_row_test`](FormalResearch/Discrete/FanClusterHierarchy.lean):
  for every d≥3 there is such a sequence with d+1 active rows.
  Every proper row restriction has a uniform factor. The full
  sequence fails already at density 1/d. A restriction really is
  the original pattern cropped to the specified later rows, with
  all their earlier neighbours retained. No claim about arbitrary
  edge deletions or induced subgraphs is needed.

### Exact threshold

Let d≥2 be fixed. Take d copies of a row with earlier neighbour
set U, |U|=a. Join one more row with neighbour set W, |W|=b≥a,
at a single shared earlier site. In the exceptional core there
are exactly these d+1 rows. Disjoint reverse stars outside the
core, isolates, repeated edges and zero-prior atoms are harmless.

Set

    c_d = (1/d)(1−1/d)^(d−1),     λ_d = c_d^(−1/d).

[`cluster_iff`, `cluster_one_density`](FormalResearch/Discrete/FanClusterFamily.lean)
prove equivalence of the following for any such family:

1. a uniform factor over all finite priors and positive-density relations;
2. a uniform factor just at density 1/d;
3. some fixed K≥1, 1<x<λ_d with b≤K x^a throughout.

The formal growth predicate tests every d-fold repeated set against
every overlapping row, including a coincident row. In this shape
the additional tests have b=a and are automatically bounded by a
constant times x^a. Conversely the necessary test is valid in
**arbitrary ambient patterns**, without the single-overlap hypothesis.

The base is 2 at d=2 and [decreases strictly](FormalResearch/Discrete/FanClusterStrict.lean)
thereafter. Indeed c_d maximizes P(1−P)^(d−1). Evaluating the next
maximum at P=1/d is enough for strictness when d>2; compare c₂ and
c₃ separately. Thus at b=a+⌊λ_d^a⌋ all smaller repeated blocks are
strictly subcritical. One remaining small row uses Section XXXVI;
omitting the large row gives a rectangle. This proves the hierarchy,
including a common factor for the finitely many possible row counts.

### Why one density suffices for necessity

Fix an alleged C, let P=1/d and choose a small fixed δ>0 with
Cδ≤1/8. Set h=1−P+δP. There exist Q<1 and 0<ε≤δ with

    c_d < Q^d < (Q(1+ε))^d ≤ P h^(d−1).

Let β=δ Q^a, L=P(1−βε), D=P(1+(1−β)ε).
A low column has mass 1−β and degree L; the high columns share
mass β equally. Every high column requires the same earlier sector
of mass h and its own independent permission of probability D/h.
The low neighbourhood covers the complement of the sector and
enough of the sector to reach mass L. The overall density is P.

[Every fit](FormalResearch/Discrete/FanClusterCover.lean) has the
large row low, the shared site in both sectors, or all d small rows
high. The first two terms cost at most C((L/P)^b+δ). In the last
case charge all d rows **and all a earlier sites**. Distinct high
labels give a prior numerator at most β^d [h(D/h)^d]^a and price
P^(a(d+1)), hence cost at most Cδ^d. The high-label collision cost
is at most C d²/(N P^(a(d+1))) for N equally likely high labels.
[Let N grow](FormalResearch/Discrete/FanClusterTest.lean) only after
all other parameters are fixed; each test is finite. Bernoulli then
forces bQ^a ≤ 2C/(δε). See [`cluster_necessary`](FormalResearch/Discrete/FanClusterNecessary.lean).

### A simultaneous sampler

Now P is the actual density; let D(y) be the earlier mass accepting y.
Pick 0<η≤1/8 with x^d(1+η)^d c_d≤1. Let G consist of columns of
degree at least P(1−1/(8b)). Write Z for the earlier values accepting
at least P^b/64 mass from G and h for their probability.
At the shared site in Z, attach the large row by restricting its
prior to accepting G-columns and filling its private earlier sites
independently in its neighbourhood. This costs [at most 128](FormalResearch/Discrete/FanClusterJoin.lean)
beyond the path prices.

For the d small rows, given an earlier tuple X, let f(X,y)≥0 and
L(X)=E_y f(X,y). Tilt X by

    g(X) = min(H L(X), (H L(X))^d) / H,

then draw the d columns independently with relative weights f/L.
Tuples with L=0 have zero tilted mass. For k earlier pins let E'
average over the remaining earlier coordinates. If P^a f≤B and
P^(a+k) E' f(·,y)≤N for each y, then l≥1 pinned columns cost at most
(HB)^(l−1)N before division by E g. Indeed g≤H^(l−1)L^l; bound
l−1 factors pointwise and integrate the last. With no pinned column
use g≤L. [`cluster_control_pay`](FormalResearch/Discrete/FanClusterControl.lean)
and [`cluster_transfer`](FormalResearch/Discrete/FanClusterTransfer.lean)
implement this for every cylinder of one common law.

* **Large zone**, h+P≥1+η: f=P^(−a) on tuples with shared site in Z
  and every site accepting y, zero otherwise. Put H=8/η², B=N=1.
  Writing M=E D^a/P^a≥1, the surviving mean E L≥η² M/4: a column
  with D≥P−η/2 intersects Z in mass at least η/2, and the remaining
  columns contribute at most (1−η/2)P^a to the original moment.
  [Clipping](FormalResearch/Discrete/FanClusterTallPay.lean) costs
  at most 1/H, leaving E g≥M/H. Earlier-only pins cost at most M by
  the moment inequality from Section XXXVI's predecessors.
* **Small zone**, h+P≤1+η: write D' for degree inside Z, and β for
  the mass meeting the same degree cut using D'. The expected
  degree lost on G is at most P^b/64. This implies P≤3/4 here, and
  b P^(b−1)≤4 gives [β≥P/(16b)](FormalResearch/Discrete/FanClusterSupply.lean).
  Use f=1/(β D'^a) on these columns with all U-sites in Z accepting
  y, zero otherwise. Then E L=1 on a support of prior mass at most
  H=h^a. The tangent bound gives [E g≥retained(d)](FormalResearch/Discrete/FanClusterShortKeep.lean).
  Earlier-only pins cost at most 2. Take B=2/β and N=P^a B.
  If HB≤1, use P^a≤2h^a. Otherwise the worst case is l=d. For a≥d,
  P h^(d−1) x^d≤1 by the [scalar maximum](FormalResearch/Discrete/FanClusterMax.lean).
  Raising it to a−d absorbs the apparent inverse powers of P, giving
  [cost ≤max(2,(32K x^d)^d)](FormalResearch/Discrete/FanClusterRate.lean).
  When a<d, b is bounded and the existing bounded-core sampler applies.

The [full upper theorem](FormalResearch/Discrete/FanClusterUpper.lean)
does not optimize these constants.

### Checks and recovery

`python3 -B scripts/check_cluster.py` uses exact fractions and
independent marginalization of all positive cylinders in four shapes
over two-letter tables and prior pairs including zero weights:
892 large-zone and 352 small-zone cases; 1,287,040 positive cylinders.
It checks 24 permission controls by explicit summation. In the
four-row example, s=512, δ=1/100, ε=1/2000, Q=53/100 and
N=10⁶·3^(4a) high labels rule out C=95 by the finite collision bound
and (1−βε)^b≤1/(1+bβε); the huge table is not materialized.

Forty modules passed the pinned `lake build` (3,224 jobs),
`lake env lean FormalResearch/Audit.lean` (2,519 named checks;
only propext, Classical.choice and Quot.sound), proof-token scan,
`python3 -B scripts/check_imports.py` and
`lake env leanchecker --fresh FormalResearch`. No priority claim.

## Pointwise path budgets XXXVIII: a density switch at a finite alphabet cap

[Section XXXVII](https://github.com/mingulov/formal-research/commit/3ea112cc9ff4465214fef7723ca7012117a2bf67)
found that testing one fixed density, 1/d, suffices for the
repeated-row family over unrestricted finite alphabets. **This
conclusion fails with an exponential alphabet cap.** The distinction
is between constants uniform over a family and constants uniform
also over density. No individual finite pattern lacks a finite factor.

### Statements

There are d identical rows with the same a earlier neighbours and one
row with b≥a earlier neighbours meeting that set at just one site.
Use the same simultaneous pointwise cylinder guarantee as before:
one supported law must pay at most C times the prior times
P^(−path price), on *all* pins at once. The two part laws can be
different, with arbitrary atoms, including zeros. Limit their
common target alphabet to at most 3⌊t^a⌋ letters.

Fix d≥3 and any real 1<t≤d−1. Set

    P₀ = 1/(1+t),   λ = (1+t)/t^((d−1)/d).

* [Exact joint criterion](FormalResearch/Discrete/FanFiniteFamily.lean)
  (`finite_family_iff`): a family has a common factor, simultaneously
  in width and density 0<P≤1, iff b≤K x^a for some fixed K≥1 and
  1<x<λ. The formal parameters m,n omit the common site: a=m+1,
  b=n+1. The proof tests the equivalent inequality
  x^d P₀^d t^(d−1)<1. The [necessary test](FormalResearch/Discrete/FanFiniteNecessary.lean)
  also applies to these rows inside an arbitrary ambient pattern.
* [Quantifier separation](FormalResearch/Discrete/FanFiniteSeparation.lean)
  (`finite_separation`): at b=a+⌊λ^a⌋, every fixed P has a common
  factor over all widths. One factor even works for the whole interval
  0<P≤P₀. But for every C there exists ε>0 such that **every**
  P∈(P₀,P₀+ε) defeats C for all sufficiently large a, with the
  cutoff allowed to depend on P. Thus no joint constant exists and
  no finite collection of fixed densities detects this failure.
  At t=d−1 the critical base agrees with Section XXXVII, while
  the conclusion at P=1/d itself is now the opposite.
* [The same four rows](FormalResearch/Discrete/FanFiniteFour.lean)
  (`finite_four`): a=3s, b=7^s+1, d=3. The family has a common
  factor at t=5/4 but not at t=2, since 27/4<7<729/100.
  These statements concern caps, not a promise of a uniform prior.

### Why there is a switch

In the small-zone argument of XXXVII let H be the rich columns in
the zone, of mass β≥P/(16b). Instead of drawing the columns conditionally on all earlier values,
[repeat a single column](FormalResearch/Discrete/FanFiniteDiagonal.lean)
v∈H, giving it weight q(v)^d, where q is its prior. Draw the a
neighbours independently from that column inside the zone.
The unnormalized mass is S=∑_{v∈H}q(v)^d≥β^d/|V|^(d−1).
With no later pins the whole S is retained. With l≥1 later pins
at most one value v survives, and

    (P^a)^l q(v)^(d−l) ≤ max((P^a)^d,q(v)^d).

This [pays for all pins](FormalResearch/Discrete/FanFinitePay.lean)
with a uniform factor if (P x)^d t^(d−1)≤1. The equality is
allowed here. This proof avoids a truncation loss from rare labels.

For P>P₀ the [strict tangent](FormalResearch/Discrete/FanFiniteSlope.lean)
gives P(1−P)^(d−1)<P₀(1−P₀)^(d−1)=λ^(−d). Use the
[local version](FormalResearch/Discrete/FanFiniteSmall.lean) of the
diffuse sampler from XXXVII with small slack in the zone-mass cut.
Slack can be chosen jointly when x<λ, or just for fixed P when
x=λ. The large-zone argument and the large row extension are
unchanged. Equality in the scalar tangent at the switch cannot
justify a joint bound; the next construction rules one out.

### Why a small enough table still obstructs

Use an m×m matrix of independent Bernoulli(α) permissions,
m=⌊t^a⌋. A letter is a sector tag in {0,1,2} plus an independent
uniform index in {1,...,m}. Take P just above P₀ and h=tP with
P+h−1=δP small. The high columns have total mass β=u Q^a.
They require the high sector of earlier mass h and a permitted
matrix entry. Low columns require membership in an earlier sector
of mass L overlapping the high sector in L+h−1. For a matrix with
mean high degree D≥P(1+ε), take L=P−β(D−P)/(1−β), giving
density *exactly* P, (L+h−1)/P≤δ and L/P≤1−βε.

Three events [cover every satisfying assignment](FormalResearch/Discrete/FanFiniteCover.lean):
the b neighbours all lie in the low sector, the common site lies
in both sectors, or all d small rows use high labels and the full
a×d grid is permitted. The grid price includes the extra P^(−a)
for the earlier pins. A union bound throwing away all collisions
would be too expensive at this alphabet size.

Instead, conditional on the sampled indices the matrix contributes
α^(number of distinct earlier indices × number of distinct later indices).
[Weighted occupancy](FormalResearch/Discrete/FanFiniteBudget.lean)
charges a repeat as a conditional probability rather than an exceptional
event. With α=(1+2ε)/t and γ=(1+3ε)/t, once
a/m≤(γ−α)α^(d−1), the expected all-high price is at most

    h^a β^d (γ^a+d/m)^d / P^(a(d+1)).

One can choose 1/λ<Q<1 with Q^d h γ^d≤P^(d+1) and u small.
The [weighted test](FormalResearch/Discrete/FanFiniteWeight.lean)
handles *all* matrices by using D−P(1+ε) on the left: nonpositive
for bad matrices, and of expectation Pε>0. Thus no separate
concentration assumption is needed. Averaging forces b Q^a bounded.
The [finite cutoff correction](FormalResearch/Discrete/FanFiniteAdjustRate.lean)
inflates γ and shrinks Q reciprocally at small sizes, changing only
the prefactor. For each C the same escape argument works throughout
a [right neighbourhood](FormalResearch/Discrete/FanFiniteJump.lean)
of P₀. The upper and lower arguments prove boundedness thresholds,
not optimal numerical constants.

### Checks

`python3 -B scripts/check_finite.py` constructed 1,039 nonempty
diagonal laws including the large-row extension, independently
marginalizing 414,782 positive cylinders. The exact arithmetic
checks include 90 occupancy laws and 9,504 direct weighted matrix
evaluations. A separate numerical consequence of the cover and
expectation inequalities at s=512 rules out C=100 at P=120/359
using at most 3·2^1536 letters, without materializing a huge matrix.
That illustrative numerical substitution is checked by the script;
the general theorems above are proved in Lean.

The thirty-three modules passed the pinned `lake build` (3,257 jobs),
`lake env lean FormalResearch/Audit.lean` (2,603 named checks;
only propext, Classical.choice and Quot.sound), proof-token scan,
`python3 -B scripts/check_imports.py` and
`lake env leanchecker --fresh FormalResearch`. No priority claim.

## Pointwise path budgets XXXIX: the full fixed-density alphabet curve

[Section XXXVIII](https://github.com/mingulov/formal-research/commit/67b98676871d11e0da02cde1f89e37e83c6c2183)
found a density at which the two uniformity questions separate.
Here is an exact test at **any fixed density**, allowing the
alphabet cap N≥3 to vary independently across the family. In particular
the sequence need not be regular, monotone or even divergent.

### Criterion

As before, d≥2 identical rows of width a meet a row of width b≥a
in one earlier site, with arbitrary part laws and finite relations.
The cap is an upper bound on the **common** alphabet size, not on
the number of rows or the denominator of a probability.

* For fixed 0<P≤1/2, [`phase_iff`](FormalResearch/Discrete/FanPhaseUnrounded.lean)
  gives a common factor over the family if and only if there exists
  a real B>(1−P)/P such that the following is bounded:

      (b P^a)^d min(N,B^a)^(d−1).

  The Lean widths m,n again mean a=m+1 and b=n+1. Both B and the
  bound must work simultaneously at every index. The proof first
  uses min(⌊N/3⌋,⌊B^a⌋) and then removes all rounding at cost
  at most 5^(d−1).
* For fixed 1/2<P≤1, [`phase_high`](FormalResearch/Discrete/FanPhaseHigh.lean)
  requires **no growth restriction**, even with no alphabet cap.
  Either the zone is large enough for the existing extension or a rich
  column in that zone forces P(1−1/(8b))≤1+η−P. Taking
  0<η<2P−1 bounds b in the latter case.

Write r=(1−P)/P, P≤1/2. For N≤L r^a with fixed L, the
[low-cap test](FormalResearch/Discrete/FanPhaseLow.lean)
is exactly boundedness of (b P^a)^d N^(d−1). Thus for
N=3⌊t^a⌋ with 1≤t≤r, the critical rate
1/(P t^((d−1)/d)) is **included**, up to a fixed prefactor.
For t>r the [strict test](FormalResearch/Discrete/FanPhaseRich.lean)
is b≤K x^a for some 1<x<[P(1−P)^(d−1)]^(−1/d).
At any fixed 0<P<1/2 and b of order P^(−a), even very slowly
growing caps destroy a bound which holds for every fixed cap.

At P=1/d this yields a sharp switch at t=d−1.
[`phase_restore`](FormalResearch/Discrete/FanPhaseRestore.lean)
proves that every t>d−1 recovers unrestricted **joint** boundedness
just by testing P=1/d under that cap. For d≥3 the endpoint itself
does not, by the preceding section.

### The useful pins are not necessarily all the pins

Suppose a common factor C≥1 exists. Choose a small δ>0 with
Cδ≤1/8 and h=1−P+δP. Pick B strictly between r and h/P,
then ε>0 so small that for α=(1+2ε)P/h and γ=(1+3ε)P/h,

    γ B ≤ 1,      h γ² B ≤ P.

Use m=min(⌊N/3⌋,⌊B^a⌋) index labels per sector. An m×m iid
Bernoulli(α) permission table and the low-degree adjustment are
as in XXXVIII. A bounded number of labels is handled by the
[three-letter test](FormalResearch/Discrete/FanPhasePlain.lean).

**Trim the earlier grid.** Take only ℓ earlier pins, the smallest
number with m≤B^ℓ. Then ℓ≤a and
[ℓ/m≤(γ−α)α^(d−1)](FormalResearch/Discrete/FanPhaseTrim.lean)
for all sufficiently large m, even where a/m is arbitrarily large.
The d later pins still pay their full original price ad, not ℓd.

**Split the all-high event.** If all d later indices coincide, use
only the later pins. Otherwise use the ℓ selected earlier pins too.
With j≥2 distinct indices, the [weighted occupancy calculation](FormalResearch/Discrete/FanPhaseOccupancy.lean)
from XXXVIII bounds the mean contribution of the earlier sites
after pricing by

    (h/P)^ℓ γ^(ℓj) ≤ m^(1−j).

For j=1 the same right-hand side is 1: exactly why the diagonal
must not be charged earlier pins. Both parts now use the same
later occupancy estimate with weight 1/m. Each contributes at most
m [β(1+d)/m]^d / P^(ad) in expectation, where β is the mass of
high labels. For b≥8C/(δ P ε) choose β=4C/(b ε).
[Integrating the weighted test](FormalResearch/Discrete/FanPhaseIntegrate.lean)
and [clearing denominators](FormalResearch/Discrete/FanPhasePrice.lean)
gives

    (b P^a)^d m^(d−1) ≤ 4C [4C(1+d)]^d / (P ε^(d+1)).

The proof also handles all smaller b and the finite m cutoff,
and the [necessary test](FormalResearch/Discrete/FanPhaseNecessary.lean)
applies to the displayed rows inside larger ambient patterns.
For sufficiency use the [power-weighted diagonal](FormalResearch/Discrete/FanPhaseDiagonal.lean)
if the label count is the smaller scale. Otherwise the truncated
test gives a strictly subcritical [width bound](FormalResearch/Discrete/FanPhaseBase.lean),
so the [diffuse sampler](FormalResearch/Discrete/FanPhaseDiffuse.lean)
works independently of alphabet size.

### Checks

`python3 -B scripts/check_phase.py` performed 2,112 exhaustive
weighted table evaluations and 64 trimmed moment checks; the cap
sweep included 72 caps not divisible by three. A negative control
quantifies the failure of taking all a earlier pins. For d=3,
m=2^17 and a=8m, remove the common later multiplier β^d/P^(ad).
The expected mixed contribution exceeds 2^524237 without trimming,
but is at most 2^(−28) using 17 earlier sites. This is a comparison
of two charges in a proof, **not** of the optimum sampler constants.
The exact integer substitutions at a=10^6, b=3^a, P=1/3 rule
out C=10 already with N=3a² and 40 earlier pins. No huge array
is materialized and the numerical examples are not additional
Lean declarations.

The 23 modules passed the pinned `lake build` (3,280 jobs),
`lake env lean FormalResearch/Audit.lean` (2,651 named checks;
only propext, Classical.choice and Quot.sound), proof-token scan,
`python3 -B scripts/check_imports.py` and
`lake env leanchecker --fresh FormalResearch`. No priority claim.


## Pointwise path budgets XL: the two-letter exception

[Section XXXIX](https://github.com/mingulov/formal-research/commit/1426c7179d993bfd2a14074287c31acb426ef8d5)
required at least three letters. The missing case changes the answer
by more than a constant or a polynomial. Here all bounds concern the
same repeated-row pattern: d copies of one width-a row and a width-b
row (1≤a≤b) overlapping it in one earlier site. The natural number
inputs m,n again mean a=m+1, b=n+1. The two part laws may differ,
atoms may vanish, and a single joint law must pay for every cylinder.

### The thresholds

* For fixed d≥1 and **at most two letters**, even when the prescribed
  density P moves arbitrarily with the widths, [boundedness is equivalent](FormalResearch/Discrete/FanDichotomyExact.lean)
  to a finite upper bound on

      b (1−2P) P^(a−1).

  The sign is intentional. One constant works over **all** P≥1/2
  in the feasible range with no width condition. At fixed P<1/2
  the width threshold is b=O(P^(−a)), including the endpoint.
* A [common factor over all positive densities](FormalResearch/Discrete/FanDichotomyJoint.lean)
  on two letters exists if and only if b=O(a·2^a). The test at
  P=1/2−1/(4a) sees this threshold to within a constant.
* For fixed d≥2 and any sequence of caps **3≤N≤M** with fixed finite M,
  [the joint threshold](FormalResearch/Discrete/FanDichotomyExamples.lean)
  is b=O(x^a) for **some x<2**, with 1<x. This excludes even
  2^a divided by a fixed polynomial. It is the joint, not the
  fixed-density, condition.

The results are uniform over relations, not a comparison restricted
to one forbidden-entry pattern. Conversely the following failures
need just one relation on the indicated alphabet.

### Why two letters change the proof

For necessity use the equality relation. Give the high later label
mass β=P^a/(8C), enlarging C to at least one, and choose earlier
low mass L=(P−β)/(1−2β) at P≤1/2. A successful assignment must have
one chosen copy high or every earlier site in the b-row low.
This [cover](FormalResearch/Discrete/FanDichotomyCover.lean) gives

    1 ≤ C (β/P^a + (L/P)^b).

Since L/P≤1−β(1−2P)/P, the [decay test](FormalResearch/Discrete/FanDichotomyLower.lean)
bounds the score by 16C². Maximizing the score up to constants uses
the tangent inequality at 2P and a Bernoulli lower bound at the
[probe](FormalResearch/Discrete/FanDichotomyProbe.lean).

For sufficiency let H≥P≥L be high and low column degrees and β
the high mass. A common column may be used in all d copies if it
has enough mass and retains degree P(1−1/(8a)) in the extension
zone of the b-row. A full-degree cutoff at width **b**, plus
column mass at least P^b/64, preserves its neighbors in this zone.
The proof uses [two different widths](FormalResearch/Discrete/FanDichotomySelect.lean),
not the stronger cutoff at b in both roles.

After the heavy cases, assume β<1/4 and L fails the b-cutoff.
Then β>P^b/64 by the tangent inequality. If β≥P^a/64, repeat the
high column. Otherwise L passes the a-cutoff. For H=1 all earlier
mass survives in the zone and the low column works. For H<1,
two distinct proper supports with unequal degrees on a binary
alphabet are [disjoint](FormalResearch/Discrete/FanDichotomyLabels.lean).
Therefore L+H≤1 and P−L≤2β(1−2P). Failure of the b-cutoff now
[pays](FormalResearch/Discrete/FanDichotomyPayment.lean) for the rare
column: P^a≤16β b(1−2P)P^(a−1). For a score bounded above by K,
the [sampler](FormalResearch/Discrete/FanDichotomyUpper.lean)
works with 256·max(64,16K)^d.

On three letters two proper supports may overlap. For fixed C≥1
take δ=1/(16C). On the short interval 1/2≤P≤1/2+δ/16 the choice
H=1−P+δP gives H≥P(1+δ/2). Put β=(δP/2)P^a and adjust the low
degree to keep density P. The overlap at the common site costs
at most Cδ. The resulting [pressure bound](FormalResearch/Discrete/FanDichotomyPressure.lean)
is b P^a≤4C/((δP/2)(δ/2)). Any one P strictly above 1/2 in this
interval forces a strict rate loss. Conversely the
[finite diagonal](FormalResearch/Discrete/FanDichotomyCapped.lean)
has bounded cost when b P^(a−1) is bounded, uniformly as P tends to
zero. For P≥1/x>1/2 the large-zone sampler or a uniform width
bound finishes [the proof](FormalResearch/Discrete/FanDichotomyTernary.lean).

### Three ways to see the boundary

1. For b=2^a and fixed d≥2, [two letters pass jointly](FormalResearch/Discrete/FanDichotomyEscape.lean).
   Every fixed finite cap works jointly for P≤1/2 and separately
   at every fixed P>1/2. But for any C, **every** P in a sufficiently
   small right neighborhood of 1/2 fails on three letters at all
   sufficiently large a. How large a must be can depend on P.
2. At b=a·2^a two letters still pass jointly. On three, the
   [one fixed density P=1/2](FormalResearch/Discrete/FanDichotomyPolynomial.lean)
   already rules out any common factor.
3. At b=a^r·2^a with fixed integer r≥2, even **binary** fixed-density
   and joint boundedness [differ](FormalResearch/Discrete/FanDichotomyPolynomial.lean).
   Every fixed density works on two letters, but no common factor
   does. Thus the phenomenon itself is not exclusive to three letters.

### Independent checks

`python3 -B scripts/check_dichotomy.py` searches rectangular product
laws, independently of the extension construction. It tested all 16
binary relation masks and 9×9 prior pairs on five width/multiplicity
choices (5,515 positive-density cases), including zero-mass labels.
It directly summed 91,854 priced cylinders, checked the mass and support,
and compared 480 matching-law two-word budgets to the two-event cover.
The rectangular values are upper bounds, not an optimization over
arbitrary correlated laws. Exact substitutions in the three-letter
pressure bound rule out C=10 at a=32768, b=2^a, P=1281/2560 and
at a=10^7, b=a·2^a, P=1/2. No exponentially long row was materialized.

All 15 new modules passed the pinned `lake build` (3,295 jobs),
`lake env lean FormalResearch/Audit.lean` (2,690 named checks, only
propext, Classical.choice and Quot.sound), proof-token scan,
`python3 -B scripts/check_imports.py` and
`lake env leanchecker --fresh FormalResearch`. No priority claim.


## Pointwise path budgets XLI: how many copies really matter?

[Section XL](https://github.com/mingulov/formal-research/commit/2327a1baa295ef52efbd7adc1fac1c6607b22dc8)
kept d fixed. Now let **d≥1 vary arbitrarily** in the same family:
d copies of the width-a row, one width-b row, a≤b, and one shared
earlier site. The part laws may differ. The two widths and even
the alphabet cap may vary from one index to the next.

### The multiplicity obstruction disappears at width two

* For two letters and **moving** positive densities, the
  [exact test](FormalResearch/Discrete/FanSpreadExact.lean) is
  boundedness from above of the following two quantities:

      b (1−2P) P^(a−1),      d (1−P) · 1[a=1].

* For the [joint test on two letters](FormalResearch/Discrete/FanSpreadJoint.lean),
  over all positive densities, this becomes b=O(a·2^a) and
  bounded d **on indices where a=1**.
* For [bounded caps 3≤N≤M](FormalResearch/Discrete/FanSpreadFinite.lean),
  the joint test is b=O(x^a) for some 1<x<2, with the same condition
  on d where a=1. No d dependence at wider rows. For caps crossing
  between 1, 2 and 3 or more, use the corresponding condition on
  each subfamily, as in [spreadRates](FormalResearch/Discrete/FanSpreadRates.lean).
  Caps below two impose no condition. The m,n inputs still encode a−1,b−1.

In each of these equivalences it makes **no difference to boundedness**
whether we allow arbitrary correlations or only
[products of restrictions](FormalResearch/Discrete/FanSpreadProduct.lean).
The latter draw each coordinate independently after fixing a positive-mass
subset of its reference law. All sets are chosen in advance, not after
seeing other draws. This does not assert equality of optimal costs.

### Proof

**One copy versus many.** The two-letter equality test and the
three-letter pressure test from XL need just one copy and the hub.
They give the width restrictions without any cost depending on d.
When a=1 the [binary OR test](FormalResearch/Discrete/FanSpreadOne.lean)
adds d(1−P)≤8C². For C≥1 and P<1 set q=1−(1−P)/(4C).
The universal earlier mass is P(1−q)/(1−Pq)≤P/(4C).
Outside this event every one of the d later vertices must take
its high label, costing at most C q^d. The inverse Bernoulli
bound gives the claim.

**Independent construction.** Use one rectangle X×Y at the
repeated row, and another Z×H at the large row, paying for
[X∩Z at the one shared site](FormalResearch/Discrete/FanSpreadRectangle.lean).
For example, a positive conditional restriction of mass m at a slot
of path price w costs at most max(1,P^w/m). Multiply these factors:
even a prescription on a strict subset of coordinates is covered.
The decisive feature is that once the later mass of Y reaches P^a
the d repetitions are **free**.

On two letters with a≥2, use the higher-degree column on all rows
if its mass β is at least P^a. Otherwise the [other degree L](FormalResearch/Discrete/FanSpreadSmall.lean)
satisfies L≥P/2 and a(P−L)≤P by the tangent inequality. If the two
degrees sum to more than one, the low support is contained in the
high one up to null sets. Use their common neighborhood on the
a-row with unrestricted later labels, and either repeat that
construction or use the high column at the b-row, according as
β≤P^b or β≥P^b. The [resulting price](FormalResearch/Discrete/FanSpreadCommon.lean)
is at most exp(5). Otherwise P≤1/2 and the low column alone works:
P/L≤1+4(1−2P)P^(a−1). Each earlier slot pays this ratio at most once.

At a=1 and P≤7/8 the second test bounds d; it suffices to accept
a factor of two per later slot when β≥P/2. At higher densities
pick a hub label with degree at least 7P/8 and mass at least
P^b/(8M). Inside its neighborhood, [choose an earlier label](FormalResearch/Discrete/FanSpreadDense.lean)
of mass at least 1/(4M) with row degree at least 1−4(1−P).
Thus the d-copy multiplier is at most exp(6d(1−P)).

**Any fixed cap M.** For a≥2 bounded and b bounded, the set of
earlier labels of degree at least P² has mass at least P/2.
Choosing [one such label](FormalResearch/Discrete/FanSpreadShort.lean)
of mass at least P/(2M) for every earlier site lets every copy draw
independently at unit cost. This treats all short rows, apart from
the separate singleton case.

For large a choose 1/2<Q<1/x. If P≤Q then 9Mb P^(a−1)≤1 eventually.
One [hub label](FormalResearch/Discrete/FanSpreadHub.lean)
of mass at least P/(9Mb) with degree P−O(P/b) works everywhere.
For P≥Q we need a rectangle with later mass at least P^a
and earlier mass at least P−O_M(1/a). Write λ=a(1−P).

* If λ≥162M, split the power at ⌊a/2⌋ to get λ² P^a≤9.
  A [single column](FormalResearch/Discrete/FanSpreadFar.lean)
  with degree ≥P−1/a and mass at least P/(M(1+8λ)) suffices.
* If λ≤162M and P<1, keep all later labels of mass at least
  (1−P^a)/M. The discarded mass is at most 1−P^a. Missing even
  one kept label costs an earlier site at least (1−P^a)/M in
  rejection probability. Thus the [common earlier support](FormalResearch/Discrete/FanSpreadNear.lean)
  loses at most M(1−P)/(1−P^a)≤M(1+λ)/a. At P=1 the prior itself works.

In both cases the intersection with the good hub neighborhood
[has mass bounded below](FormalResearch/Discrete/FanSpreadAbove.lean)
by Q−1/2 for large enough a. Every earlier cost is now either
1+O_M(1/a), 1+O(1/b), or a bounded one-time cost. The resulting
[uniform construction](FormalResearch/Discrete/FanSpreadUniform.lean)
also applies to arbitrary labelled instances of this shape.

### Independent checks

`python3 -B scripts/check_spread.py` searches repeated and hub
support subsets over all 512 ternary masks with four prior pairs and
two width choices. All 4,026 positive-density cases admitted a single
rectangle scheme valid for **every** d; in this restricted search
448 cases required more than one, and the largest price was 4.
The script also checks 40 OR examples on either side of the
singleton scale. A separate exact calculation for two independent
uniform bits per edge in the OR relation, a=b=d=1, compares all
27 cylinders: optimum 27/26 with correlation versus 3/2 for
product draws. These numerical checks are not extra Lean theorems.

All 22 new modules passed the pinned `lake build` (3,317 jobs),
`lake env lean FormalResearch/Audit.lean` (2,750 named checks; only
propext, Classical.choice and Quot.sound), proof-token and import
checks, and `lake env leanchecker --fresh FormalResearch`.
No priority claim.


## Pointwise path budgets XLII: the exact price of independence

[Section XLI](https://github.com/mingulov/formal-research/commit/030df88fe44d8518350b2c52a3c0b202dd320325)
showed that, with a bounded alphabet, independence does not change
**whether** the cluster family admits a uniform factor. It can change
**how large** the factor must be by an exponential in the alphabet size.

### Exact separation, including the leading constant

For each integer a≥3 let both widths be a and let d=2a. Use 2a real
letters and a dummy; take the earlier law uniform on the real letters.
Choose P>0 by P^(a−1)=1/2. With q=P/(1−1/(2a)), the later law puts
mass q uniformly on the real letters and the remainder on the dummy.
An edge accepts exactly when the later letter is real and the two
letters differ. Thus its density is P.

The [end-to-end theorem](FormalResearch/Discrete/FanPermitExact.lean)
gives the following two optima on this **same instance**:

* unrestricted sampling: **1**;
* independent sampling, even allowing arbitrary dependencies
  within each side but not between sides:

      (2P)^a · [P/(1−1/a)]^(a−1) · (2a−1)/4.

This is [asymptotic to](FormalResearch/Discrete/FanPermitLimit.lean)
**(e/8) a·2^a**. Even covering the support of a C-sampler by L
cross-compatible sets requires L·C at least the displayed optimum.

For the unit sampler, draw all earlier letters from their priors,
then condition each later letter on its own constraints. Each active
row excludes at most a real letters and retains mass at least
q/2≥P/2=P^a. [The conditional construction](FormalResearch/Discrete/FanPermitCondition.lean)
checks every cylinder, not only full assignments.

### Why the product optimum reduces to two subsets

A [cross-compatible cell](FormalResearch/Discrete/FanPermitBox.lean)
is an event on which the earlier part of any supported draw and
the later part of any other supported draw fit together. Consider
such a cell of mass τ>0. Project its support onto each slot; write
m for that projection's reference mass and w for its path weight.
Pin precisely the slots with m<P^w to membership in their projected
sets. Cylinder comparison extends to these local events, giving

    τ · ∏ max(1,P^w/m) ≤ C.

All masses are positive, by applying the same comparison on every
slot. Independent restrictions to the projected sets therefore
[cost at most C/τ](FormalResearch/Discrete/FanPermitFees.lean).
Take the heaviest cell of an L-cover. This proves the L·C bound;
a law with independent sides has just one cell, so even full
coordinate independence costs nothing extra. The conclusion
requires neither disjoint cells nor independence inside a cell.

For any alphabet of size N, group draws by the set of letters used
on the repeated slots and the single hub letter. This gives
[at most N·2^N cells](FormalResearch/Discrete/FanPermitAlphabet.lean),
independent of both widths and the copy count. A single complete
bipartite block needs only 2^N. Thus exponential dependence on N is
necessary and sufficient in order of growth, without a claim about
the optimal universal base.

There is also an [exact test](FormalResearch/Discrete/FanPermitOptimal.lean)
at each instance and factor. Take Y to be the union of the repeated
later supports and H the hub support. The earlier supports can be
enlarged to their full common neighborhoods X and Z, using X∩Z at
the shared site. Each copy can then use all of Y. The five fees
x,w,z,y,t are max(1, nominal power / reference mass) at X,Z,X∩Z,Y,H
respectively, where the powers are P,P,P,P^a,P^b. Skip zero masses.
Minimize over at most 4^N ordered pairs of subsets:

    x^(a−1) w^(b−1) z y^d t.

### Evaluating that test

In the example above let s=k/(2a), where k is the size of Y.
Then x,z≥P/(1−s) and y≥max(1,(2a−1)/(4as)).
The integer gap [forces y²≥2(1−s)](FormalResearch/Discrete/FanPermitScale.lean):
either s≥1/2 or k≤a−1, in which case 4ys≥1+2s and
2y≥3−2s. Hence x^(a−1) z y^(2a)≥(2P)^a.
For the hub let s now denote the fraction occupied by H.
The [tangent bound](FormalResearch/Discrete/FanPermitHub.lean)

    (1−s)^(a−1) · a s ≤ (1−1/a)^(a−1)

gives the remaining two factors. Equality is attained by
[choosing a letters for Y and two of those for H](FormalResearch/Discrete/FanPermitUpper.lean).
The shared site therefore pays only the repeated-side fee.

### Arbitrary caps in the joint independent problem

The [complete independent test](FormalResearch/Discrete/FanPermitArbitrary.lean)
is exactly the rates from XLI **and bounded alphabet caps**.
Indeed, on any one nonempty row of width a, choose P^a=1/2.
Take a Boolean cube of size 2^m, with independent Bernoulli(P)
earlier bits and a uniform choice among m one-hot later queries.
The queried bit must be true. If k queries occur on this row under
a sampler with independent sides, all its parents have ones in
all k positions. The [whole-row projection](FormalResearch/Discrete/FanPermitQuery.lean)
gives 1/4≤C (k/m)·2^(−k)≤C/(2m). Hence m≤2C for every
2^m beneath the cap, regardless of width. This contrasts with
[fixed d≥2 and equal widths](FormalResearch/Discrete/FanPermitContrast.lean):
there a uniform correlated factor exists without any alphabet cap.

### Checks

`python3 -B scripts/check_permit.py` checked 511 positive ternary
instances, comparing 68,329 feasible ordered support triples to the
two-set reduction; 120 optimal factors exceeded one. Raising fees
to the power a−1 gives rational arithmetic in the thinned example.
The script checked 22 optima for 3≤a≤24, including 61,708 explicit
admissible subset pairs for a=3,4, and 73,602 query supports with widths.
These finite controls are separate from the Lean theorems.

All 22 modules passed the pinned `lake build` (3,339 jobs),
`lake env lean FormalResearch/Audit.lean` (2,808 named checks;
only propext, Classical.choice and Quot.sound), proof-token and
import checks, and `lake env leanchecker --fresh FormalResearch`.
No priority claim.


## Pointwise path budgets XLIII: where the long width drops out

[Section XLII](https://github.com/mingulov/formal-research/commit/faa1571c894e76a03c12e514c3e6fec60ec969af)
tested independent sampling simultaneously over *all* densities.
Which densities actually require the alphabet to stay bounded?
Here d≥1 is fixed; the widths 1≤a≤b and alphabet cap N≥3 may all
vary, with no relation between their growth rates. As before the
Lean arguments to `clusterPattern` are d, a−1 and b−1. One factor
must cover every allowed choice of priors and relation, including
unequal priors, zero masses and smaller alphabets.

### The classifications

* For [fixed 0<P<1](FormalResearch/Discrete/FanApertureExact.lean)
  a uniform independent factor exists exactly when **w N P^a** is
  bounded, with w=b at P≤1/2 and **w=a at P>1/2**. No logarithmic loss.
* For [varying P in a compact subinterval of (0,1)](FormalResearch/Discrete/FanApertureUniform.lean)
  the same test holds with the switch moved to **some fixed Q>1/2**:
  w=b at P≤Q, w=a above Q. The order of quantifiers matters.
  For instance, a=2^k, b=a², N=2^a/a and P=1/2+1/(10a) pass
  the pointwise short-width test since (1+1/(5a))^a≤exp(1/5).
  Yet every fixed Q>1/2 eventually charges the long width, with
  score at least a. Thus no uniform independent factor exists.
* To cover [all 0<P≤D for fixed 0<D<1](FormalResearch/Discrete/FanApertureBand.lean)
  test **a N D^a** and **b N min(D,Q)^a** for some Q>1/2.
  For D≤1/2 testing just the endpoint D suffices.
* To cover [all Q≤P≤1 for fixed 1/2<Q<1](FormalResearch/Discrete/FanApertureComplete.lean)
  the exact condition is **bounded caps**, with no restrictions
  on the widths. This last equivalence does not require N≥3.

The compact-window condition is not a claim that every family must
use a prescribed breakpoint. A single choice above 1/2 must work
for that family. The fixed-density and moving-window statements are
for independent sampling (equivalently, independent sides by XLII).
The binary exception is real; see XL and XLI.

### Why the switch is sharp

For the upper bound a [single late letter](FormalResearch/Discrete/FanSpreadHub.lean)
at scale b has prior mass at least P/(9bN), and earlier neighborhood
of mass at least P/(1+1/b). Restricting to this letter on every
late site costs a bounded factor if b N P^a is bounded at fixed P.
Above 1/2, [choose letters separately](FormalResearch/Discrete/FanApertureHigh.lean)
at scales k a and k b. With 2/k≤P−1/2, their earlier neighborhoods
overlap by at least P−1/2, enough for the single shared site.
The hub now needs only b N P^b, at most a N P^a/(1−P).

For necessity take m=floor(N/3). The [incidence-table lemma](FormalResearch/Discrete/FanApertureTable.lean)
gives, for each required density threshold τ<1, a constant r and
an m×m table of mean A≥τ with every all-ones rectangle of area
less than r m. Indeed, at success probability α in (τ,1) the
union bound over 4^m pairs is (4α^r)^m. Choose r so this is less
than α−τ, then compare to the expected mean α.

Use three earlier classes with masses L+h−1, 1−h and 1−L,
each spread uniformly over m indices. Late low labels see classes
one and two. Late high labels (total mass β, split evenly) see one
and three subject to the incidence table. Choose h a little above
max(P,1−P), with hA≥P(1+ε), and tune L for exact density
(1−β)L+βhA=P. In the large-width regime take β=4C/(wε).
Then C(L/P)^w≤1/4. The [five projection tests](FormalResearch/Discrete/FanApertureDemand.lean)
rule out low labels on the repeated support if w=a. If w=b, they
first rule them out on the hub. A low repeated label would then
[confine the shared site](FormalResearch/Discrete/FanApertureSector.lean)
to mass at most L+h−1<P/C. This last strict inequality holds up
to a fixed positive margin beyond 1/2 when C is fixed and P stays
in a compact window.

So the repeated support is high. Its prior mass is ≥P^a/C, and
the shared earlier support has mass ≥P/C. Their index projections
form an all-ones rectangle, hence
[m P^a≤C² β r/P](FormalResearch/Discrete/FanApertureArea.lean).
This gives the required w, since N≤5m. The
[small-width fallback](FormalResearch/Discrete/FanApertureTest.lean)
uses β=1 and h=P/A. For the tail through full density, one combines
a fixed-density probe with the Boolean query obstruction from XLII
at P^a=1/2.

### Checks

`python3 -B scripts/check_aperture.py` exhausts all 528 binary
tables of widths two and three, checks 21 exact union estimates
and 195,651 paid support pairs across 449 two-sector instances.
Of these, 8,391 meet the sufficient forced-high hypotheses.
It also checks ten examples approaching 1/2 from above and thirty
cutoff floors, using rational arithmetic. These are diagnostics,
not a replacement for the unbounded proofs.

All 18 modules passed the pinned `lake build` (3,357 jobs),
`lake env lean FormalResearch/Audit.lean` (2,847 named checks;
only propext, Classical.choice and Quot.sound), proof-token and
import checks, and `lake env leanchecker --fresh FormalResearch`.
No priority claim.


## Pointwise path budgets XLIV: the golden threshold and the cost of growing two parameters

[Section XLIII](https://github.com/mingulov/formal-research/commit/9baf3801949fbeb300defe437d588801f26cc0b5)
allowed a growing alphabet cap, with d fixed. Here fix 0<P<1 and
allow the two widths 1≤a≤b and copy count d≥1 to vary. For **every
fixed cap M** ask for a factor C(M) uniform in the family, the priors
and the target relation of exact density P. A single factor for
unbounded alphabets is not required. Nor is this a claim about
necessity at each particular cap, e.g. M=2.

### The switch

Fix just a, allowing **all** d and b. The
[exact test](FormalResearch/Discrete/FanGameSwitch.lean) is

    P^(a+1) ≤ 2P−1.

For a=2 this means **P≥(√5−1)/2**, including the endpoint.
Below the switch one finite target, independent of b and d, forces
a factor ≥K^min(d,b−1)/M² for some K>1, even with arbitrary
correlations. Above or at it the upper bound uses only independent
coordinate restrictions.

More generally the [complete test](FormalResearch/Discrete/FanGameExact.lean)
for any family is:

* d is bounded where a=1.
* For P≤1/2, also require bounded b P^a.
* For P>1/2, instead require bounded min(d,b−1) on the indices
  where P^(a+1)>2P−1. There are only finitely many such short
  widths, even if there are infinitely many such indices.

In the family theorems m=a−1 and n=b−1. The
[rate predicate](FormalResearch/Discrete/FanGameRates.lean) and
the criterion are the same for correlated and independent sampling.

### Why one edge decides a fixed target

Write D(x) for a row degree under the later prior q, and E(y) for
a column degree under the earlier prior p. For a fixed finite target
and a fixed short width, a uniform factor over all d,b exists
[exactly when](FormalResearch/Discrete/FanGameInstance.lean)
some edge x,y has positive prior on both ends, D(x)≥P^a and E(y)≥P.

Indeed, split a successful sample by the letters x,y at the shared
earlier site and the later hub. The heaviest cell has probability
at least 1/M². This is **not** in general a cross-compatible cell.
But all d repeated letters must be neighbors of x, and every
nonshared hub parent must be a neighbor of y. Charge just the
deficient coordinate projections of this cell as in XLII. With
[z,w,u,t](FormalResearch/Discrete/FanGameEdge.lean) equal respectively
to P/p(x), P/E(y), P^a/D(x), P^b/q(y), each raised to at least one
by taking a maximum, we get

    w^(b−1) z u^d t ≤ M² C.

For any such edge, [pinning every short parent](FormalResearch/Discrete/FanGamePoint.lean)
to x, the hub to y, and restricting the rest to their neighborhoods
costs only a further z^(a−1) times the left side. In particular
one may upgrade C to (M² C)^a, an alternative to XLII's
alphabet-exponential bound. On a fixed target with no qualifying
edge, the finite minimum of max(w,u) over supported edges exceeds one.

### The endpoint needs uniformity in the weights

Let u=P^a and let B be the earlier rows of degree <u.
Averaging gives P≤1−(1−u)p(B), so uP≤2P−1 forces p(B)≤P.
This alone does not give an atom of uniformly positive mass
outside B in a near-optimal column at equality.

The remedy is a [frozen credit](FormalResearch/Discrete/FanGameCredit.lean).
For fixed relation and mask B take a limiting earlier law p of a
hypothetical bad sequence. If p(B)<P set f=0. If p(B)=P put

    F(y)=p(B∩N(y)),     f(y)=(F(y)−uP)/2.

Against **every** later law keeping the B-row degrees ≤u,
the mean of f is nonpositive. At each y either E(y)−f(y)<P
strictly or f(y)≥0 and p(N(y)∖B)>0. Indeed F<uP implies the
strict alternative by E≤F+1−P, and zero good overlap implies it
by E=F≤P and u<1.

The credit stays fixed as the earlier law varies nearby.
[Compactness](FormalResearch/Discrete/FanGameCompact.lean)
and [finiteness of the masks and relations](FormalResearch/Discrete/FanGameUniform.lean)
give one δ>0 such that for each earlier law a credit exists and
score E−f≥P−δ guarantees f≥0 and good overlap ≥δ. No continuity
of the threshold mask or convergence of the later laws is needed.
Since the score has mean ≥P and is ≤2, a column within P/(2b)
of the required score has q-mass at least P/(4bM).
For b large this [simultaneously pays the hub](FormalResearch/Discrete/FanGameHub.lean)
and supplies an earlier good atom of mass ≥δ/M. All d copies
are free. Bounded b uses the short-block argument of XLI.

### Exact lower construction

Below the switch choose a rational v strictly between
max(0,(2P−1)/P) and u. Split the earlier law into a class of mass h
and its complement. A high column, of total mass β, accepts exactly
the first class. Low columns accept all of the complement and a
balanced fraction v of the first class. Translate a fixed subset
on a finite cycle to give [both margins exactly v](FormalResearch/Discrete/FanGameCyclic.lean).
Choose

    β = min((u−v)/2,(1−P)/2),   D = β+(1−β)v,
    h = (1−β−P)/(1−β−D).

Then h>P, first-class rows have degree D<u, and low columns
have degree 1−h+hv<P. The density is exactly P; no edge qualifies.

For varying widths, the [low-density construction](FormalResearch/Discrete/FanGameLow.lean)
chooses a hub at a smaller scale j proportional to b so its mass
reaches P^a, making all repetitions free. At high density
[large a is automatic](FormalResearch/Discrete/FanGameHigh.lean)
by XLI. Only finitely many smaller widths remain; each uses the
endpoint argument, a bounded-b construction, or XLIII for bounded d.

### Uniform squares are a different question

For rational 0<P<1, both laws uniform on the same alphabet,
[the exact condition](FormalResearch/Discrete/FanGameMatrices.lean)
is just bounded min(d,b−1) **separately for each fixed a** with
P^(a+1)>2P−1. Necessity lifts the rational construction above
[by cloning to a single uniform alphabet](FormalResearch/Discrete/FanGameLift.lean).
For sufficiency, when M P^a≤1 one high-degree column already gives
a [unit sampler](FormalResearch/Discrete/FanGameSquare.lean).
In the finitely many remaining widths, positive atoms cannot shrink.

This distinction is strict. At P=1/2, b=a·2^a+1 and a growing
through all positive integers, even with arbitrary d, every fixed
cap of uniform squares [eventually costs exactly one](FormalResearch/Discrete/FanGameContrast.lean).
With arbitrary priors there is no uniform factor even on three letters.

### Checks

`python3 -B scripts/check_game.py` compared the edge test to
119,080 admissible pairs of later supports in 6,008 target/width
cases, including zero-prior letters. There were 72 cases without
a qualifying edge and 1,476 uniform cases in the large-width unit
regime. It also checked 29 exact subcritical constructions, explicitly
expanding 168,116 cells in the smaller tables. All controls use
rational arithmetic and are independent of the universal proofs.

All 22 modules passed the pinned `lake build` (3,379 jobs),
`lake env lean FormalResearch/Audit.lean` (2,908 named checks;
only propext, Classical.choice and Quot.sound), proof-token and
import checks, and `lake env leanchecker --fresh FormalResearch`.
No priority claim.


## Pointwise path budgets XLV: separated obstruction windows in square matrices

[Section XLIV](https://github.com/mingulov/formal-research/commit/cb9eac4bab804e789811b9ba9ff91bb43d1050a4)
reduced uniformity in the two long parameters to a single edge
of a fixed target. Now fix just the **order n, number e of ones,
and repeated width a**. Both priors are uniform on the same n letters;
the matrix need not be symmetric or have zero diagonal. Assume
1≤e≤n² and a≥1. Does a single finite factor work for **every**
such target, all copy counts d≥1 and all long widths b≥a?

There is a [linear scan](FormalResearch/Discrete/FanCutoffScan.lean)
in n integer candidates (not a bit-complexity claim). A negative
obstruction test gives an independent factor n^(a+1). A positive
test gives one fixed target forcing C≥K^min(d,b−1)/n² for some K>1,
even with arbitrary correlations. See
[cut_bounded_iff, cut_success and cut_exponential](FormalResearch/Discrete/FanCutoffDecision.lean).
Here n is the **alphabet order**; the third argument of
`clusterPattern` is b−1.

### The exact test

Set

    l = floor((e−1)/n),  s = floor((e^a−1)/n^(2a−1)),  w = e−n·l.

These floors are strict: a degree equal to the real threshold
qualifies. XLIV's free edge has row degree >s and column degree >l.
To ask if **some** matrix has no free edge, try each integer k
from max(l+1,n−l) through n. Put t=ceil(w/(k−l)). Answer yes
exactly if some candidate has t≤n and

    e ≤ k·s + (n−k)(n−t).

Indeed let k count deficient rows (degree ≤s) and t count high
columns (degree >l). Every high column sees only deficient rows.
The [three bounds](FormalResearch/Discrete/FanCutoffMargins.lean) are

    e ≤ t·k + (n−t)l,   e ≤ k·s + (n−k)(n−t),   e ≤ k·s + (n−t)l.

Since e>nl we have t≥1 and k≥l+1. If k<n−l, enlarge the **numeric
parameter** to n−l: the third bound supplies the second at that
parameter. The first bound only improves. Now choosing the smallest
t permitted by the first bound is optimal for the second.

For the converse, take n−t low columns. Fill their n−k unrestricted
rows completely. Fill the top k rows in min(s,t) high columns.
In the remaining low-column block place

    D = min(k·max(s−t,0), (n−t)(l−(n−k)))

tokens. For z=0,…,D−1 use [slot](FormalResearch/Discrete/FanCutoffSlots.lean)
(z div (s−t), z mod (n−t)). The column cycle never repeats in a row.
Every column receives at most l−(n−k) tokens. If either divisor is
zero, there are no tokens. The [result](FormalResearch/Discrete/FanCutoffCapacity.lean)
has at least e cells; trim to exactly e. Both caps are upper bounds
for the final e, so deletion preserves the required exclusions.

### First failure above one half

For **a≥2**, a uniform factor for all n≤M and all e>n²/2 exists
[if and only if M<3·2^a](FormalResearch/Discrete/FanCutoffExact.lean).
For a=2 the first failure is a 12×12 matrix with 73 ones.

In fact [every even n=2m≥3·2^a](FormalResearch/Discrete/FanCutoffSharp.lean)
has a witness with 2m²+1 ones. Use m+1 deficient rows. One column
meets exactly those rows. Every other column meets the m−1 other
rows and one of the first m deficient rows, using paired slots.
Each deficient degree is at most three, strictly below nP^a,
where P=e/n². The normal columns have degree m<nP.

For [minimality](FormalResearch/Discrete/FanCutoffMinimum.lean)
the small case n<12 is an ordinary kernel check over integer
**pairs** (n,e), not over all matrices. If n≥12 is smaller than
3·2^a we must have a≥3. Absence of a free edge forces
P^(a+1)>2P−1, hence (2P)^a≤4/3 by
[comparison with a test density](FormalResearch/Discrete/FanCutoffScale.lean).
Thus s≤3. The cuts then force even n and **exactly** e=n²/2+1.
Using j=min(a,n/2), inverse Bernoulli gives
n(2P)^j≤n+2≤3·2^j. Thus nP^a≤3, so s≤2, a contradiction.

### The obstruction areas need not form an interval

For e>n²/2 and n≥(s+1)², the test simplifies to

    8w ≤ max(s+2n−4l,0)².

Write j=k−l. The column cut requires w≤jt. The row cut forces
2j+t≤s+2n−4l. To see the integer step, put E=2k−n,
g=2l−n≥−1 and D=E+g+t−s. The row cut implies nD<E(s+t).
If D≥1, [completing a square](FormalResearch/Discrete/FanCutoffPressure.lean)
gives the contradiction

    nD−E(s+t) = (n−E)(D−1) + n−(s+1)²
                  + (E−s−1)² + E(g+1) ≥ 0.

Conversely this linear budget pays the row cut. With total
2j+t fixed, rounding j to the nearest quarter of that total
attains the floor of its square divided by eight.

In particular, take n=c·2^a for a positive integer c with
2^a≥2a(c+1). Write e=n²/2+rn+w with 0≤r<n/2 and 1≤w≤n.
The [exact bad windows](FormalResearch/Discrete/FanCutoffBands.lean)
are

    8w ≤ max(c−4r,0)².

The [key point](FormalResearch/Discrete/FanCutoffCritical.lean)
is that s≥c always, and s=c at every obstruction, by XLIV's
strict density inequality. Sufficiency uses only the cap c.

For c=4D+3 this gives D+1 separated intervals of lengths
(D−r+1)(2(D−r)+1) for r=0,…,D. The
[full set equality and exact count](FormalResearch/Discrete/FanCutoffSpectrum.lean)
give (D+1)(D+2)(4D+3)/6 distinct bad areas. Such examples exist
for **every** D. For instance c=11, a=8, n=2816 gives just 22 bad
areas above half: 15, 6, and 1 consecutive values starting one
above n²/2, n²/2+n and n²/2+2n, respectively. A bad area means
at least one obstructing matrix, not that every matrix fails.

### Checks

`python3 -B scripts/check_cutoff.py` compared 1,710 area/width
instances to 9,334 independent augmenting-path flows over all
partitions, reconstructing all 111 positive cases. Additional checks
include 79,785 direct table/width cases above half through n=4,
795,274 subcritical cut screens for a=2,…,9, 6,303,632 explicit
witness cells and 131 window/gap samples. These are diagnostics,
not the universal proofs.

All 19 modules passed the pinned `lake build` (3,398 jobs),
`lake env lean FormalResearch/Audit.lean` (2,993 named checks: one
axiom-free, all others using only subsets of propext, Classical.choice
and Quot.sound), proof-token and import checks, and
`lake env leanchecker --fresh FormalResearch`. No priority claim.


## Pointwise path budgets XLVI: three alphabet thresholds at half density

Fix a repeated width a≥1. Copies d≥1 and long width b≥a grow
independently. The two priors may differ, and the support relation
need not be symmetric. The factor bounds **every** cylinder with
its own path price. Write r=2^a.

At density **exactly** 1/2 the first obstructed caps M are:

| Quantifiers | First failure |
| --- | ---: |
| One factor for all weighted targets on ≤M letters | 3 if a≥2; 2 if a=1 |
| A separate factor for each fixed weighted target on ≤M letters | r+2 |
| Uniform priors on ≤M letters | 8r²−15r+2 for a≥5 |

The last line starts 12, 78, 402, 1826 for a=1,2,3,4.
By contrast, if one allows **all densities strictly above** half,
[XLV](https://github.com/mingulov/formal-research/commit/a864b27273301f0ee131314ccd579573041dcab9)
gives 3r for uniform priors and a≥2. Thus at a=2 the three entries
at half are 3, 6 and 78, but just above half a 12×12 uniform table
already fails. The positive constructions use independent coordinates;
the obstructions allow arbitrary correlations.

### Fixed means fixed before the two long parameters grow

See [toll_half_all and toll_growth](FormalResearch/Discrete/FanTollGrowth.lean).
A fixed failure is exponential: a single instance forces
K^min(d,b−1) ≤ M²C with K>1. In particular merely changing the
weights as b,d grow is genuinely stronger than fixing them.
[Below half](FormalResearch/Discrete/FanTollLow.lean), 0<P<1/2, a
fixed binary equality relation already fails for every width a.
In the other direction a cap of one is vacuous at nontrivial density.

Here is the key [weighted counting argument](FormalResearch/Discrete/FanTollHeavy.lean).
Suppose P≥1/2, u=P^a≤1/2 and no supported edge has row mass
at least u and column mass at least P. Let B consist of all rows
of mass below u, and h be their total prior. Some row lies outside B.
Supported columns of degree E≥P meet only B up to null atoms. Thus
h≥P, and equality would force every supported column to have degree
P and see all the positive mass in B, contradicting deficiency.

No atom in B has prior w>P. Otherwise every supported column
containing it has degree above P. Hence on supported columns

    E ≤ 1−h + (w+h−1)·1[atom seen] + mass seen in the rest of B.

Averaging gives P<1−h+u(2h−1)≤1/2. Now let I count the B rows
seen in a column. Then

    E ≤ 1−h + (P+h−1) I.

Indeed I=1 uses the atom bound (a high column then has degree ≤P);
for I≥2 even a high column has degree ≤h. The mean of I is the
sum of the deficient row degrees, so **1<|B|u**. This proves safety
for each fixed target on at most r+1 letters at half.

For the [matching construction](FormalResearch/Discrete/FanTollOption.lean)
put m=r+1. On each side there is one special atom and m equal
ordinary atoms. Special sees ordinary and vice versa; between
ordinary atoms keep only the matching. Set

    β = 1/(2r(r+1)),   h = (1/2−β)/(1−2β−(1−β)/m).

Special atoms have earlier mass 1−h and later mass β.
[Full support, exact density and the exponential bound](FormalResearch/Discrete/FanTollSharp.lean)
hold with K=1+1/(2(r+1)(r²−1)); no optimality of K is asserted.
For a=2 the two sets of weights are (19,19,19,19,19,56)/151
and (39,39,39,39,39,5)/200, with K=151/150.

The [general criterion](FormalResearch/Discrete/FanTollExact.lean)
also covers 1/2≤P<1, u=P^a≤1/2, (m−1)u≤1<mu and
2P−1<P/m. The first fixed obstruction then needs exactly m+1
letters. This does not classify every density above half.

### Uniform sampling: the eleven missing orders

The least obstructed [cap](FormalResearch/Discrete/FanTollCap.lean)
does not tell the whole story. At an [exact order n](FormalResearch/Discrete/FanTollSpectrum.lean),
a fixed exponentially bad matrix exists if and only if n is even,
at least the stated threshold, and **not** one of the following:

* a=3: 408.
* a=4: 1838 and 1840.
* a≥5: the eleven even integers 8r²−14r−20 through 8r²−14r.

For a=1,2 there are no omissions. At every other order the independent
factor n^(a+1) works. Odd order cannot have exactly half its cells
occupied. For instance a=5 first fails at 7714, fails through 7722
on even orders, becomes safe from 7724 through 7744, and fails at
every even order from 7746 onward.

To see the arithmetic, put n=2m, s=floor((2m−1)/r), k=m+x.
The [two cuts](FormalResearch/Discrete/FanTollGrid.lean) from XLV reduce to

    1≤x≤m,   1≤t≤2m,   2m≤(x+1)t,   2mx+mt≤(m+x)s+xt.

Eliminate t and use sr<2m to obtain

    2m(x²+m) ≤ s(x²+m+x(m+1)),   (r−1)(x²+m)<x(m+1).

With R=r−1, the [second inequality](FormalResearch/Discrete/FanTollPivot.lean)
forces x>R and m≥4R²−1, using
R(x−2R)²+(x−2R)≥0 on integers.
Thus R(x²+m)≥(4R²−1)x. The
[first inequality](FormalResearch/Discrete/FanTollRound.lean) then rules out
s≤8R−8. Since r is even this gives 2m≥8r²−15r+2.

For r≥32, the [first band](FormalResearch/Discrete/FanTollFill.lean)
has s=8r−15. Taking x=2r+1 and t=4r−11 covers the band
up to 2m=8r²−14r−22. In the last eleven even orders,
[the two cuts together](FormalResearch/Discrete/FanTollHoles.lean)
force 2x+t=8r−9. To bound it below, maximize (x+1)t
at fixed 2x+t. To bound it above, add the two cuts and
complete a square in x. At equality the second cut forces
x≥2r+1, contradicting the first cut. From s≥8r−14 onward,
keep x=2r+1 and take [t=s−4r+4](FormalResearch/Discrete/FanTollTail.lean).
The four small widths use the same infinite-tail argument after
a [finite kernel check](FormalResearch/Discrete/FanTollSkipped.lean)
over the residual orders and row counts. In Lean the third argument
of `clusterPattern` is b−1, not b.

### Checks

`python3 -B scripts/check_toll.py` tested 1,095,758 positive-density
weighted cases, including 175,700 at exactly half and 882,416 with
zero atoms, plus 49 exact full-support witnesses. The independent
integer checks covered 5,979 uniform half-area instances and
821,243 cut margins. These diagnostics do not replace the proofs.

All 24 modules passed the pinned `lake build` (3,422 jobs),
`lake env lean FormalResearch/Audit.lean` (3,064 named checks: one
axiom-free, the rest within propext, Classical.choice and Quot.sound),
proof-token and import checks, and
`lake env leanchecker --fresh FormalResearch`. No priority claim.


## Pointwise path budgets XLVII: the sharp ternary growth profile

The [preceding section](https://github.com/mingulov/formal-research/commit/4cf3432fc523977dbf3fd2c0e125989503bd3654)
shows that a common factor over all weighted targets at half
density already fails on three letters, even though each fixed
ternary target is safe. How quickly does that common factor grow?

For all repeated widths **a≥2**, long widths **b≥a** and copy
counts **d≥1** put

    t = max(1, b/2^a),   F = (t/(1+log t))^(d/(d+1)).

Here log is natural. Uniformly in all three parameters the optimal
factor has [order F](FormalResearch/Discrete/FanGaugeExact.lean).
Specifically any factor valid for every ternary target of density
1/2 is at least F/16 even allowing correlated laws. A constant
times F suffices with independent coordinates, with an absolute
constant. No optimization of that prefactor is claimed.
The theorem also holds with cap M≥3 and an M-dependent constant
when M(M−1)≤3·2^(a−2). No claim here about larger alphabets.

Thus even the power of the logarithm varies with the number of
copies. With t large, d=1 gives order sqrt(t/log t), while for
d≥log t the order is t/log t. The meanings of a,b,d in
`gauge_canonical` are the actual widths and copy count.

### Every copy contributes to the lower bound

Write u=2^(−a). A ternary [cover](FormalResearch/Discrete/FanGaugeCover.lean)
has an earlier bridge row and two rows accepting only high and
only low, respectively. Later mass β is high, the rest low.
Let L,H be the two neighborhood masses (low, high).
The bridge mass is L+H−1. If the hub is low then its b parents
all lie in a set of mass L. If the hub is high and some repeated
letter is low, the shared site must be the bridge. Otherwise
all d repeated letters are high. Consequently

    1 ≤ C ((β/u)^d + (2L)^b + 2(L+H−1)).

Write C=s^d and choose
[β=u/(4s), ε=1/(8C), D=βε/(1−2β)](FormalResearch/Discrete/FanGaugeInput.lean).
Then L=1/2−D and H=1/2+D+ε give exact density 1/2. The first
and last terms after multiplying by C are each ≤1/4. Exponential
decay of the middle term forces

    b u ≤ 16 C s (1+log C).

### A bridge costs once, not once per parent

Conversely suppose b u ≤ 4 C s (1+log C) with C=s^d and s≥1.
Write E for the column degrees; let β=max(u/s,2^(−b)).
Any column of degree ≥1/2 with later mass ≥β
[pays for everything](FormalResearch/Discrete/FanGaugePay.lean)
by repetition. Otherwise choose a column z of mass ≥1/M.
Its degree is 1/2−δ. Some other column y has surplus A=E(y)−1/2
with [q(y)A≥δ/K](FormalResearch/Discrete/FanGaugeSurplus.lean),
where K=M(M−1). In the range Ku≤3/4 we have A≥4δ/3,
so δ≤3/8 and E(z)≥1/8.

If 24bδ≤1+log C then z alone works. Otherwise q(y)≥2δ/K
pays the hub up to a constant, and β≤96 C δ. The two columns
have common earlier mass ≥A−δ≥A/4≥δ/(4Kβ).
[Use z on every short copy and y at the hub](FormalResearch/Discrete/FanGaugeCross.lean).
Long-only parents are free. Each short-only parent costs at most
exp(8δ), and 2δ≤Ku with au≤1. Only the single common parent
pays order C.

For M=3, a=2 the preceding surplus estimate might be too weak.
If A<4δ/3 then [the third column](FormalResearch/Discrete/FanGaugeThird.lean)
is also high, both high columns have mass ≥1/12 and together
they have mass ≥1/4. If their common earlier mass is ≥1/8,
use both as the repeated support. Otherwise at least one has
overlap ≥1/16 with z and [separate roles](FormalResearch/Discrete/FanGaugeThree.lean)
again suffice. The two scalar tests give the stated F by
[explicit power and log comparisons](FormalResearch/Discrete/FanGaugeProfile.lean).

### Checks

`python3 -B scripts/check_gauge.py` compared 12,800 compatible
support pairs across 1,130 exact-density cases. Another 27 calibrated
covers used full support on both sides (a split low column), testing
1,323 support pairs against the correlated lower certificate.
All comparisons use rational arithmetic with dyadic enclosures for
logarithms. The checks are separate from the universal proofs.

All 16 modules passed the pinned `lake build` (3,438 jobs),
`lake env lean FormalResearch/Audit.lean` (3,097 named checks: one
axiom-free, the rest within propext, Classical.choice and Quot.sound),
proof-token and import checks, and
`lake env leanchecker --fresh FormalResearch`. No priority claim.


## Pointwise path budgets XLVIII: the last fixed-safe alphabet

The [ternary profile](https://github.com/mingulov/formal-research/commit/1bcbf5be7f3396b8ffce7e2fd9bd649c4a54f6d9)
is **not** the order at the last cap that is safe for each fixed
weighted relation. Take short width a≥2, long width b≥a and d≥1
copies. Keep density exactly 1/2. Write

    r = 2^a,   M = r+1,   m = r−1,
    t = max(1, b/(2m²a)),   L = t/(1+log t).

At this cap [the optimal common factor](FormalResearch/Discrete/FanCuspExact.lean)
is **of order L^a** when d≥(2m+3)a log L. Precisely, a product law
works with factor `cuspConstant a m` times L^a for **every d**;
when the copy condition holds, even arbitrary joint laws need a
factor at least L^a/(3m+2) in the worst case. For fixed a this is
order (b/log b)^a already with logarithmically many copies, versus
order b/log b on three letters in that range. The prefactor depends
on a and has not been optimized. The lower assertion is not
claimed uniformly down to d=1.

### Why all short parents can become expensive together

The [single full-support witness](FormalResearch/Discrete/FanCuspLoss.lean)
comes before both the proposed factor and the law competing for it.
Let δ=1/(4m²L). Give the two bulk rows G,B and m light rows T_i
respective masses

    x=1/2−2mδ,   y=1/2−(2m²−3m)δ,   z=(2m−1)δ.

The special column H sees B and all light rows. Ordinary column i
sees G and just T_i; the residual column sees only G. Give H and
each ordinary column mass β=2/(2m+3); the residual gets β/2.
The density is exactly 1/2.

If the hub is not H its b parents fit a neighborhood of mass
at most 1/2−δ. Otherwise either all short copies have the same
nonresidual label, or H and one ordinary i are **both** used by
short copies. In the latter case **all a** short parents must be
T_i: every one is tested by both labels. Applying the three
[cylinder bounds](FormalResearch/Discrete/FanCuspCover.lean) gives

    1 ≤ C [r(1−2δ)^b + r(rβ)^d + m(2z)^a].

Each power in brackets is at most L^(−a) under the stated copy
condition. In contrast, the ternary bridge could be charged once.

### Why the exponent cannot be larger

Put u=1/r, τ=1/(16m²L), η=u²τ/(100M), and call a column rare
when its mass is below ητ. Write D for row degrees, E for column
degrees. The [edge dichotomy](FormalResearch/Discrete/FanCuspEdge.lean)
finds a nonrare column and a neighbor with D≥u such that either

* the row weighs ≥1/(4M) and E≥1/2−τ, or
* the row weighs ≥η and E≥1/2.

In the first case pay exp(4bτ) for the long block. In the second
pay order L per short parent. Both [product samplers](FormalResearch/Discrete/FanCuspSampler.lean)
pay a bounded hub price since L²·2^(−b)≤3.

To see why some such edge must exist, suppose otherwise. The rows
B with D<u have mass h. A row outside B of weight ≥1/(4M)
exists by averaging. On its nonrare neighbors there is a deficit
of τ. Nonrare high columns see B except for mass ≤Mη. Balance
forces ξ=h−1/2>uτ/2. A [heavy-row calculation](FormalResearch/Discrete/FanCuspHeavy.lean)
rules out an individual deficient row of weight above 1/2.

Let I count deficient neighbors. Nonrare columns satisfy
E≤1−h+ξ I+Mη. The mean of I is ≤|B|u. Averaging forces |B|≥r:
even one fewer leaves ξu more than the total errors. Thus
[only one good row G remains](FormalResearch/Discrete/FanCuspSaturation.lean).
The Mη error now disappears. On any nonrare column seeing G
and a deficient row the same affine bound has slack ≥τ.
Consequently [each deficient row overlaps G](FormalResearch/Discrete/FanCuspOverlap.lean)
on column mass ≤2Mη. Its degree is at most min(u,1−D(G)+2Mη).
Averaging degrees then gives density strictly below 1/2,
the contradiction.

### Checks

`python3 -B scripts/check_cusp.py` checked cheap edges on 17,146
exact-half cases at three tolerances (51,438 checks). On seven
positive witnesses it enumerated 196,213 compatible support pairs
and compared the exact product optimum with the joint-law lower
certificate using rational arithmetic. The script is independent
of the universal proofs.

All 19 modules passed the pinned `lake build` (3,457 jobs),
`lake env lean FormalResearch/Audit.lean` (3,137 named checks: one
axiom-free, the rest within propext, Classical.choice and Quot.sound),
proof-token and import checks, and
`lake env leanchecker --fresh FormalResearch`. No priority claim.


## Pointwise path budgets XLIX: the full one-letter jump

This closes the gap between three letters and the
[last fixed-safe cap](https://github.com/mingulov/formal-research/commit/23aa6f4efe83f726a96a3ea788976bc30da174b5).
Keep the actual widths a≥2, b≥a, copies d≥1, and density exactly
1/2. For r=2^a define

    t=max(1,b/r),    F=(t/(1+log t))^(d/(d+1)).

**Every cap from 3 through r has order F**, uniformly over b and d
for each fixed a. [The lower bound](FormalResearch/Discrete/FanRimExact.lean)
F/16 permits arbitrary dependence; the upper bound
`rimConstant a r` times F uses independent coordinates. Unlike
XLVII for three letters, this prefactor can grow with a.

At r+1 the order becomes (b/log b)^a rather than b/log b when
d is sufficiently large compared with log b (constants depend on a).
[The jump theorem](FormalResearch/Discrete/FanRimJump.lean)
uses the very same pattern at both caps: with m=r−1 and L as in
XLVIII, all targets through r allow independent factor
`rimSlope a m` times L, while a positive target on exactly r+1
requires factor ≥L^a/(3m+2) even with correlations.
[For any proposed ratio D](FormalResearch/Discrete/FanRimSeparate.lean)
choose s≥1 above (3m+2)D times `rimSlope a m`. The change in
cap defeats D at **every** b≥8m²as², d≥(2m+3)a log b. In
particular this is a jump from four to five letters at a=2.

### Why a single common position suffices at cap r

Put u=1/r. Here is the new [sampling dichotomy](FormalResearch/Discrete/FanRimPay.lean)
for a cap M with Mu≤1. Fix 0<τ≤1/32 and let α=u²/(128M).
Call a row macro if its prior is at least α, a column large
if its prior is at least u, and a column high if its degree is
at least 1/2 and its prior at least ατ. Write D,E for row and
column degrees. At least one of these is possible:

* A macro row with D≥u sees a column of weight ≥ατ and E≥1/2−τ.
* A large column of degree ≥1/4 and a high column overlap
  on earlier mass ≥ατ.

The first route absorbs the small long-block deficit. For the
second, repeat the large column and use the high one at the
hub. Only the single shared site pays order 1/τ.

To prove it, suppose both fail. Let B be the union of high
neighborhoods and h its mass. Macro rows in B have D<u; the
total prior on the others in B is ≤Mα. Thus the contribution of
B to the mean degree is ≤uh+Mα and h≤3/4. On the other hand a
macro row with D≥u exists. It sees only deficits ≥τ except on
rare columns of weight <ατ. Averaging forces ξ=h−1/2≥uτ/2.

Every large column has degree at most 1−h+Mατ: trivial below
1/4, and otherwise use the failed overlap test with all high
columns. Meanwhile on high columns the excess satisfies
E−1/2≤ξE/h. Hence if K is the total weight of large columns,

    h ξ K ≤ ξ(uh+Mα) + 2Mατ.

[This forces K<3u/2](FormalResearch/Discrete/FanRimNarrow.lean).
At least one large column exists since Mu≤1. A second label
of mass below u/2 would leave total mass below one, so every
label is funded at ≥u/2.

[Only one label can be near half](FormalResearch/Discrete/FanRimUnique.lean).
Two such columns would have disjoint macro neighborhoods, since
a shared macro row would have D≥u. Yet their union has mass
at most 3/4 by the same macro-row argument. Their degrees
cannot both reach 1/2−τ. Thus the unique peak weighs <u; one
large column weighs ≥u and pays for its surplus up to Mατ.
All remaining labels are deficient by τ and weigh at least
3/8 in total. This contradicts exact half density.

### Recovering the copy-count dependence

Write F=s^d. If s≥4M(M−1), the XLVII surplus proof applies
[with the actual cutoff](FormalResearch/Discrete/FanRimSparse.lean)
max(u/s,2^(−b)), using s≤F≤b. Otherwise take M=r and
τ=1/(64M²(M−1)F). The profile inequality bu≤4Fs(1+log F)
gives 4bτ≤1+log F. The first sampling route costs order
exp(4bτ), the second order 1/τ, and the hub cost is bounded
since b·2^(−b)≤1. This gives the required order F throughout.

### Checks

`python3 -B scripts/check_rim.py` ran 65,574 direct integer
dichotomy checks on 21,858 exact-half four-letter cases. For
a=2,…,7 it also gives positive examples where only the crossing
route works at r, and where both routes fail at r+1. These
controls are separate from the proof of the optimal rates.

All 16 modules passed the pinned `lake build` (3,473 jobs),
`lake env lean FormalResearch/Audit.lean` (3,167 named checks: one
axiom-free, the rest within propext, Classical.choice and Quot.sound),
proof-token and import checks, and
`lake env leanchecker --fresh FormalResearch`. No priority claim.


## Pointwise path budgets L: the two-price threshold

The [one-letter jump](https://github.com/mingulov/formal-research/commit/dc3bacbb469966b5063bd10a514e1bdf321874a6)
leaves a question at the last safe cap: what happens **during**
the transition to the larger power, as copies are added?

Write a≥2, b≥a, d≥1 for short width, long width and copy count.
Keep density 1/2 and alphabet cap r+1 where r=2^a. Set

    m=r−1,   u=1/r,   L=b/(1+log b).

For **any** test prices 0<P<Q≤u the
[finite comparison](FormalResearch/Discrete/FanRidgeCanonical.lean)
has a threshold at **2P+mQ=1**:

* Below the threshold, a factor of order at most
  max((u/P)^d, L(u/Q)^d) works by independent sampling.
* Above it, every common factor is at least a constant times
  min((u/P)^d, L(u/Q)^d, L^a), even with arbitrary dependence.

Constants depend on a,P,Q, not b,d. These are two one-sided
claims at **strict** inequalities, not equality or a constant-factor
formula across the whole transition. The [upper](FormalResearch/Discrete/FanRidgeUpper.lean)
and [lower](FormalResearch/Discrete/FanRidgeLower.lean) constants
are explicit; the former permits any positive slack up to
min(P,Q−P,1−2P−mQ).

### An ordinary repetition must also pay for the bridge

The [full-support example](FormalResearch/Discrete/FanRidgeWitness.lean)
uses the relation of XLVIII. The high label H now has weight P,
each ordinary label Q, and the residual 1−P−mQ. Choose

    D=a(1−2P)/(2P+mQ−1),   z=D/(2L),   δ=a/(2L).

Earlier weights are 1/2−δ−z on G, z on each bridge and the rest
on the other bulk row. This gives density exactly 1/2 with
positive priors if L≥2(a+(m+1)D); smaller L uses the unit lower
bound with a width-independent loss.

When the hub is H, repeating a single ordinary label i forces
the common parent to be bridge i. Pin that earlier coordinate
and **all d** later coordinates in the [same cylinder](FormalResearch/Discrete/FanRidgePin.lean).
The four alternatives give

    1 ≤ C [r(1−2δ)^b + (P/u)^d + m(2z)(Q/u)^d + m(2z)^a].

The factor 2z in the third term would be lost by bounding the
two pins separately. This is where the different prices arise.

### Why two ordinary labels can suffice

Let α=εu/(128(r+1)) for the slack ε above, τ=1/(32L).
Say a row is macro if its prior is ≥α; ignore columns lighter
than ατ for the high-column test. Denote row degrees by D_x and
column degrees by E_y. One of three [routes](FormalResearch/Discrete/FanRidgeEdge.lean)
must exist:

1. A macro row with D_x≥u sees a nonignored y with E_y≥1/2−τ.
2. A macro row with D_x≥P sees a nonignored high y (E_y≥1/2).
3. A support of weight ≥Q has common earlier mass ≥1/4, of
   which at least ατ sees a nonignored high y.

Use y at the hub. The first route absorbs a small deficit, the
second pays (u/P)^d, and the third pays (u/Q)^d plus order L
**as a multiplicative charge on the one common site**.

Suppose none exists. As in XLIX let h be the mass of the union
of nonignored high neighborhoods and put ξ=h−1/2. Macro rows here
must have degree below P. We still have uτ/2≤ξ and h≤3/4.
For K the weight of columns of prior ≥Q, the new
[pressure inequality](FormalResearch/Discrete/FanRidgePrice.lean) is

    h ξ K ≤ ξ(Ph+(r+1)α) + 2(r+1)ατ.

Consequently **every** column has prior <Q. A peak of degree
≥1/2 has prior <P. Since 2P+mQ+ε≤1, every other column weighs
at least P+ε; hence the peak is unique and has degree h.

The total deficit of the other columns equals peak prior times
ξ. Each such column therefore [shares a bridge](FormalResearch/Discrete/FanRidgeBridge.lean)
of prior ≥ατ with the peak. None is macro. Any pair of other
columns has combined weight ≥Q and degree sum ≥1−ξ; their
common earlier mass is ≥1/4 since the peak overlaps them only
on nonmacro rows. If they shared a bridge of weight ≥ατ, route
3 would apply. Thus the bridges are distinct. Counting them
together with one macro peak neighbor would
[inject the entire alphabet](FormalResearch/Discrete/FanRidgeCount.lean)
into the proper subset of peak neighbors, a contradiction.

### Checks

`python3 -B scripts/check_ridge.py` gives five positive examples
(a=2,…,6) where neither macro route nor any singleton crossing
works, but one low pair suffices. Ten positive obstruction tests
compared 2,470 compatible support pairs exactly; the strongest
tested mixed-cylinder certificate improves the earlier coarsened
one by at least 27 times. These arithmetic checks are separate
from the universal proofs.

All 24 modules passed the pinned `lake build` (3,497 jobs),
`lake env lean FormalResearch/Audit.lean` (3,207 named checks: one
axiom-free, the rest within propext, Classical.choice and Quot.sound),
proof-token and import checks, and
`lake env leanchecker --fresh FormalResearch`. No priority claim.


## Pointwise path budgets LI: the exact logarithmic transition

On the critical alphabet, [the two-price test](https://github.com/mingulov/formal-research/commit/57be1f395b81224bc40a3e46ebd2f3c331483b0a)
determines the growth exponent **throughout** the logarithmic
window. It is not a step from 1 to a. For instance with a=2
and d/log b → 1/log(3/2), the exact limiting exponent is
[log(13/8)/log(3/2)](FormalResearch/Discrete/FanCliffTilt.lean),
strictly between 1 and 2.

### Statement and scope

Use the repeated-width patterns with actual short width a≥2,
long width b≥a and d≥1 copies. Let r=2^a, m=r−1, u=1/r.
Keep density exactly 1/2. Write V for either [infimum](FormalResearch/Discrete/FanCliffValue.lean)
of common factors over **all** targets of size at most r+1.
In `cliffValue a b d o`, false allows arbitrary joint laws, true
requires independent sampling. These are not per-target infima.
No existence of an optimizer is needed.

Fix a. Along **any** sequences b → ∞, d/log b → c ∈ (0,∞),

    log V / log b → min(a, max(1, c log((2+m exp(1/c))/r))).

Both [limits](FormalResearch/Discrete/FanCliffAbove.lean) are
proved in Lean, as are the [endpoint 1](FormalResearch/Discrete/FanCliffZero.lean)
if d/log b → 0 **and d → ∞** and [endpoint a](FormalResearch/Discrete/FanCliffInfinity.lean)
if d/log b → ∞. Integer-valued sequences need not be monotone.
This is equality of logarithmic exponents, not equality of
infima or a uniform constant-factor estimate in the window.

### Both thresholds

Put x=exp(1/c)>1 and B(x)=x+(2−x)/r. There is a [unique](FormalResearch/Discrete/FanCliffRoot.lean)
y in (1,2) with y^a=B(y). The [phase diagram](FormalResearch/Discrete/FanCliffExact.lean)
is:

* x≥2 (c≤1/log 2): exponent 1.
* y<x<2: exponent log B(x)/log x, strictly between 1 and a.
  It [decreases strictly](FormalResearch/Discrete/FanCliffTilt.lean)
  with x, hence increases strictly with c.
* x≤y (c≥1/log y): exponent a.

### Why strict price inequalities suffice

For any trial exponent s>1 choose
[P=u exp(−s/c), Q=u exp((1−s)/c)](FormalResearch/Discrete/FanCliffChoice.lean).
Both finite costs (u/P)^d and L(u/Q)^d, L=b/(1+log b),
then have [exponent s](FormalResearch/Discrete/FanCliffRates.lean).
Their price sum is

    2P+mQ = exp((c log B(x)−s)/c).

A proposed lower exponent below the limit can be strictly
separated from it by such an s as long as the proposal is at
least 1; then the sum is >1, so the mixed-cylinder bound applies.
Below 1 use the ternary floor. On the other side choose an s
strictly between the limit and the proposed upper exponent
unless that exponent exceeds a, when XLVIII suffices. No
constant has to be controlled as the price sum tends to 1.

### Checks

`python3 -B scripts/check_cliff.py` encloses 23 roots (a=2,…,24)
in exact rational intervals of width 2^(−128). It tests 11,868
rational parameters, eliminating the two prices independently
and checking the two sides without logarithms: 5,911 baseline,
5,848 intermediate, 109 saturated. These are arithmetic checks of
the price argument, not finite evaluations of either infimum.

All 18 modules passed the pinned `lake build` (3,515 jobs),
`lake env lean FormalResearch/Audit.lean` (3,252 named checks: one
axiom-free, the rest within propext, Classical.choice and Quot.sound),
proof-token and import checks, and
`lake env leanchecker --fresh FormalResearch`. No priority claim.


## Pointwise path budgets LII: sharp sparse growth at the critical cap

The [logarithmic exponents](https://github.com/mingulov/formal-research/commit/bb2ac3eb1c42c2d8df3f5d2ebb7a27e5aa54eae1)
leave open the precision of the estimates and the case of
bounded copy counts. Here is a finite comparison that includes
**all** sublogarithmic counts as b grows.

As in LI take a≥2, b≥a, d≥1 copies, density 1/2, M=2^a+1,
K=M(M−1), t=max(1,b/2^a), and set

    X=t/(1+log t),   F=X^(d/(d+1)).

Whenever (4K)^(d+1)≤X, **both** optimal factors satisfy

    F/16 ≤ V ≤ slateConstant(a,M) F.

The [upper bound](FormalResearch/Discrete/FanSlateExact.lean)
is by independent sampling, the lower from XLVII permits
arbitrary laws. The condition is sufficient, not a predicted
cutoff. For fixed a it holds [eventually](FormalResearch/Discrete/FanSlateWindow.lean)
if d/log b → c with c log(4K)<1. In particular
for each fixed d, [log V/log b → d/(d+1)](FormalResearch/Discrete/FanSlateLimit.lean).
Thus the extra letter giving the power jump in XLIX costs at
most a constant factor in this range.

### Why a tiny high column does not spoil the rate

Write u=2^(−a), s=X^(1/(d+1)), so s≥4K and F=s^d.
A high column (degree ≥1/2) of prior at least
β=max(u/s,2^(−b)) suffices directly. Otherwise every high
prior is <β≤1/(4K). A column of prior ≥u is handled by
[the existing surplus argument](FormalResearch/Discrete/FanSlateMain.lean).

Suppose now all column priors are <u. Then any two sum to
at least u. Let y be high, ξ its excess above 1/2. Every
other label z must have prior ≥1/M, so y is unique. From
the [surplus balance](FormalResearch/Discrete/FanSlateDebt.lean)
each deficit δ_z satisfies

    0 < δ_z ≤ K q_y ξ ≤ ξ/4.

A row of prior ≥1/(4M) and degree ≥u exists. It sees some
low column z. If 24 b δ_z ≤ 1+log F use that row and z.
Otherwise the [far-case bound](FormalResearch/Discrete/FanSlatePay.lean)
gives F ξ bounded away from zero and q_y at least a constant
times 2^(−b), both with M-dependent constants.

If a row as above sees y, use it immediately. Otherwise
overlaps of y and any low column lie entirely on small rows.
Every pair of low columns then has common earlier mass ≥1/4.
Every low column overlaps y by at least ξ/2. Some two must
[share a bridge](FormalResearch/Discrete/FanSlateCount.lean)
of mass ≥ξ/(2M): if not, assigning a bridge to each low and
a large neighbor to y injects the alphabet into a proper
subset of itself. Repeat the pair, use y at the hub, and
pay for the bridge only once.

### Checks

`python3 -B scripts/check_slate.py` gives 24 full-support
examples, a=2,…,7 and d=1,2,4,8, all at exact density 1/2.
The tests rule out the earlier cheap routes, check 43,176 low
pairs in rational arithmetic and find exactly one significant
double crossing per example. This tests the construction, not
optimality of the constants.

All 13 modules passed the pinned `lake build` (3,528 jobs),
`lake env lean FormalResearch/Audit.lean` (3,281 named checks: one
axiom-free, the rest within propext, Classical.choice and Quot.sound),
proof-token and import checks, and
`lake env leanchecker --fresh FormalResearch`. No priority claim.


## Pointwise path budgets LIII: a sharp finite price envelope

The last fixed-safe alphabet now has a **single finite comparison**
for all copy counts. In particular, correlations do not improve
the optimal order anywhere in the transition. This strengthens
the logarithmic exponent in LI and uses the [sparse theorem](https://github.com/mingulov/formal-research/commit/8d3d33377007e26d7104562bc52afb64f50c349b)
where a direct mixed-price argument would be too expensive.

### Statement

Assume actual widths b≥a≥2, d≥1 copies and density exactly 1/2.
Let r=2^a, u=1/r, M=r+1, m=r−1, L=b/(1+log b).
Keep the ternary F from LII. For each pair of real prices

    0 < P < Q ≤ u,    g = 2P+mQ−1 > 0,

form the [test cost](FormalResearch/Discrete/FanSaddleClass.lean)

    min((u/P)^d, gL (u/Q)^d, (gL)^a).

Let E be the least common upper bound of 1, F, and all these
test costs. Then for either optimum V over all targets of size
at most M, allowing arbitrary laws or requiring independent
coordinates,

    E / saddleLoss(a,m) ≤ V ≤ saddleConstant(a,m) E.

The [comparison](FormalResearch/Discrete/FanSaddleExact.lean)
uses constants depending **only** on a. In fact
[`saddle_product`](FormalResearch/Discrete/FanSaddleCanonical.lean)
takes any valid common factor for arbitrary laws to a common
product factor with a width-only loss. This is about the worst
case over the target class, **not** a rounding theorem for a
given correlated law and the same target.

The location of the gap g in the formula matters. The factor
g^a belongs on the saturated term, just g on the crossing term,
and no loss on the single-column term. Applying L with prices
varying with d would not give these uniform bounds.

### Necessary tests

Take the full-support construction of L with D=a(1−2P)/g.
In the mixed-cylinder proof replace L by gL and D by Dg:
the same bridge size z satisfies **2z(gL)=a(1−2P)**. Hence
the loss in the [new test](FormalResearch/Discrete/FanSaddleWitness.lean)
is bounded in terms of a alone. The width range too small for
this construction has gL bounded in terms of a, so the unit
lower bound suffices. The ternary lower bound controls F.

### Sufficiency: allowing a small overshoot

Start with a simultaneous scalar upper bound C. A sufficiently
large multiple T of C, depending only on a, is ≥L outside the
sparse case. If T≥L^a use XLVIII. Otherwise balance

    (u/P)^d = T = L(u/Q)^d.

With ε=u²/(32a), either P≤u/4 and the fixed prices u/4,u in L
suffice, or the [finite tests force](FormalResearch/Discrete/FanSaddleForce.lean)

    P ≥ ε,    P+ε ≤ Q ≤ u,    2P+mQ ≤ 1+ε/16.

Indeed nearby prices would force the saturated lower obstruction
already at u(1−u/4), u(1−u/8). A larger overshoot would give
a test at P,Q exceeding C. Here the price sum may be **above**
one, so the earlier strict upper result does not apply.

Keep τ=1/(32L), α=εu/(128M) and try the three routes of L.
Any one costs at most a fixed multiple of T. Suppose none works.

1. The macro part of the high neighborhoods gives a
   [pressure inequality](FormalResearch/Discrete/FanSaddlePrice.lean)
   forcing every column prior below Q. Any two priors sum to
   at least u and at least 2P−ε/16. High columns have prior <P.
   Two highs would share only small rows yet both miss a row of
   weight >Mα, which is impossible. Call the unique high y and
   its degree 1/2+ξ.
2. Each other label has prior ≥P−ε/16. As in L, low pairs
   have large common neighborhoods. Thus no two share a
   significant bridge to y. Counting locates a
   [residual label z](FormalResearch/Discrete/FanSaddleResidual.lean)
   with overlap ≤Mατ. Write q for the column prior. A macro row
   of degree ≥u sees another cold label with deficit ≥τ.
   The deficit balance then yields **(q_y−q_z)ξ ≥ ετ/2**;
   all remaining labels have deficits ≤ξ/2.
3. [Reprice](FormalResearch/Discrete/FanSaddleChoose.lean) at
   the heaviest remaining label, of weight Q′. Then P<Q′≤Q
   and g′=2P+mQ′−1 ≥ q_y−q_z, so g′Lξ ≥ ε/64.
   Repeating this label over a shared crossing costs order
   g′L (u/Q′)^d. Alternatively, one bridge row sees both
   labels and costs order (g′L)^a. In the test at P,Q′ the
   remaining entry is T>C. Thus one of the two new
   [payments](FormalResearch/Discrete/FanSaddlePayment.lean)
   costs at most a fixed multiple of C.

### Checks

`python3 -B scripts/check_saddle.py` constructs 28 exact
full-support walls, with a=2,…,8 and positive overshoots from
ε/16 down to ε/2^30. There were 175,768 support-pair checks.
The three direct routes fail, the residual is unique and both
new payments are verified. These are tests of the finite wall
lemma for its abstract scalar L; no assertion is made that the
chosen rational values are normalized integer widths.

All 28 modules passed the pinned `lake build` (3,556 jobs),
`lake env lean FormalResearch/Audit.lean` (3,342 named checks: one
axiom-free, the rest within propext, Classical.choice and Quot.sound),
proof-token and import checks, and
`lake env leanchecker --fresh FormalResearch`. No priority claim.

## Pointwise path budgets LIV: a closed formula through both transitions

The [finite price envelope](https://github.com/mingulov/formal-research/commit/0c9688998d73500a3f62e71daa26991598f6a70e)
can be eliminated. There is **no remaining optimization**, even
when the copy count and the width are tuned to either threshold
to within a single copy.

### Formula

Keep the assumptions in LIII. For actual widths b≥a≥2, d≥1,
density 1/2 and alphabet cap 2^a+1, set u=2^(−a), m=2^a−1 and

    t = max(1, ub),            F = (t/(1+log t))^(d/(d+1)),
    L = b/(1+log b),          B = L/d,             x = B^(1/d),
    S = [u(2+m x)]^d,         H = 1+max(0,log(S/B^a)),
    G = min(L^a, 2^d, S, (BH)^a),             U = max(F,G).

In particular B may be below 1. The [closed comparison](FormalResearch/Discrete/FanMesaExact.lean)
for either optimal factor V, over all targets with at most
2^a+1 letters, is

    U / mesaDown(a) ≤ V ≤ mesaUp(a) U.

These constants depend only on the short width a. This is
order equivalence, **not** a 1+o(1) estimate, and not a
per-target comparison of independent and correlated laws.

### Upper estimate

Consider an admissible test of LIII, with gap g=2P+mQ−1>0,
and call its cost Y. We have g≤u and P≥u/2. Thus Y≤L^a, 2^d.
Write w=dg. The key [single-scale bound](FormalResearch/Discrete/FanMesaExcess.lean)
is

    Y(1+g)^d ≤ (1+w)S.

Indeed if Q≤xP use 1+g≤P(2+mx); otherwise use
x(1+g)≤Q(2+mx), x^d=B and gL=Bw. Bernoulli gives Y≤S.
For w≤4H the remaining bound Y≤(4BH)^a is immediate. For
w≥4H, use log(1+g)≥g/2, 1+w≤4 exp(w/4) and
S≤B^a exp(H) to obtain [Y≤4 B^a](FormalResearch/Discrete/FanMesaDecay.lean).
Hence E≤4^a U, for the envelope E of LIII.

### One lower test

Take c=u/4, z=c min(L,BH), g=z/L. Then cB≤z and c^a G≤z^a.
If z≤1 use E≥1. Otherwise take y=z^(1/d)>1 and balance
P=(1+g)/(2+m y), Q=yP. If Q>u replace the pair by
P=(u+g)/2, Q=u. In the latter case u/P≤y, so the second entry
cannot bind. The [resulting test](FormalResearch/Discrete/FanMesaBalance.lean)
in either case gives

    E ≥ min(z^a, [u(2+m y)/(1+g)]^d, [2/(1+g/u)]^d).

Since y^d≥c x^d, [u(2+m y)]^d≥c S. Put D=(1+g/u)^d;
both denominator losses are ≤D and log D≤H/4.
If S≤B^a then H=1. Otherwise x<2, so S≤2^d. Using
log H≤log(2a)+H/(2a) now gives the [common bound](FormalResearch/Discrete/FanMesaCommon.lean)

    D G ≤ exp(1) (2a)^a min(S, 2^d).

Consequently U≤max(1,c^(−a),exp(1)(2a)^a/c) E. In
particular the log correction cannot simply be dropped in
passing from the finite optimization to a closed expression.

### Checks

`python3 -B scripts/check_mesa.py` exercised 648 exact rational
profiles and 19,654 admissible price tests. The lower test used
434 unit bounds, 177 balanced pairs and 37 cap corrections.
This independent check brackets H by bit lengths and rounds
the root downward with explicit slack. It uses abstract L=d x^d
and rational x, not necessarily the index of any integer width.

All 12 modules passed the pinned `lake build` (3,568 jobs),
`lake env lean FormalResearch/Audit.lean` (3,370 named checks: one
axiom-free, the rest within propext, Classical.choice and Quot.sound),
proof-token and import checks, and
`lake env leanchecker --fresh FormalResearch`. No priority claim.

## Pointwise path budgets LV: the two critical windows

The [finite order formula](https://github.com/mingulov/formal-research/commit/420054ff826be7ffce4ce7240a1469a6f285d9bd)
has two distinct boundary layers. The first is a maximum of a
constant and an exponential after normalizing by L. The second
has exponential growth on the left and a power law on the right.

### Statement

Keep the hypotheses of LIV, and its notation for u=2^(−a),
m=2^a−1, L=b/(1+log b), B=L/d, and either common optimum V.
Let

    A(y) = u(2+m y),       q = d log y − log B.

For each of the two y below the respective comparison holds
**whenever q²≤d**, with constants depending only on a.
This allows perturbations on a scale much larger than log d.

* At y=2, the [onset](FormalResearch/Discrete/FanHingeOnsetRight.lean) is

      V ≍ max(L, B exp(u q)).

  The two terms cross at q=2^a log d, not at q=0.
* Let y now be the [unique root](FormalResearch/Discrete/FanCliffRoot.lean)
  in (1,2) of y^a=A(y). Put β=m y/(2+m y), γ=a−β. At the
  [second transition](FormalResearch/Discrete/FanHingeExact.lean),

      V ≍ B^a exp(γ q)     for q≤0,
      V ≍ B^a (1+q)^a      for q≥0.

  Thus the order continues rising even past the point at which
  the logarithmic exponent has reached a. At the nominal
  threshold d log y=log b+O(1) one has q=2 log log b+O_a(1),
  so the order here is (b log log b/(log b)^2)^a rather than
  the terminal (b/log b)^a.

### Why the factors are uniform

Write β=m y/(2+m y) also at y=2. The term S of LIV satisfies

    A(y)^d exp(−βq) ≤ S ≤ A(y)^d exp(−βq + 1).

Indeed S/A(y)^d is the d-th power of
1−β+β exp(−q/d). For |x|≤1 the [log error](FormalResearch/Discrete/FanHingeTangent.lean)
of this two-point expression relative to βx lies between 0
and x². The lower bound follows from 1+t≤exp t applied after
centering, the upper from exp x≤1+x+x². Now d(q/d)²≤1.

For y=2 this gives S between B exp(u q) and e times that.
The ternary contribution F in LIV is comparable to L since
L≤(2e²)^d throughout this window. For q≤0 the new term is ≤L.
For q≥0 it is ≤2^d and ≤e² B², the latter using
2q−d log 2≤2. If B≥1 it thus [fits all four caps](FormalResearch/Discrete/FanHingeOnsetLeft.lean)
up to a constant, and if B<1 the unit bound suffices.

At the second root the linearized expression is B^a exp(γ q).
For q≤0 the excess H is between 1 and 2. For q≥0 it is between
1+q and a(1+q); also (1+q)^a≤2^a exp(γ q) since γ≥a/2.
The other terms cannot change the order. In particular the
linearized term divided by 2^d is bounded by
exp(1/(4δ)), δ=log 2−a log y>0, since |q|≤δd+1/(4δ).
A similar argument [absorbs the baseline](FormalResearch/Discrete/FanHingeBaseline.lean).
The constants are not intended to be uniform as a grows.

### Checks

`python3 -B scripts/check_hinge.py` tested 1,302 in-window
profiles with b=2^n, n up to 2^60. It checked the linearization
error and explicit comparison with LIV on 412 ternary, 78 rising,
180 exponential, and 632 polynomial examples. These are
84-digit numerical diagnostics with an integer root bracket, not
certified bounds and not computations of the original infima.

All 15 modules passed the pinned `lake build` (3,583 jobs),
`lake env lean FormalResearch/Audit.lean` (3,400 named checks: one
axiom-free, the rest within propext, Classical.choice and Quot.sound),
proof-token and import checks, and
`lake env leanchecker --fresh FormalResearch`. No priority claim.

## Pointwise path budgets LVI: exact log-log shifts in the original width

The [two finite windows](https://github.com/mingulov/formal-research/commit/0d6ef82fdc5ecb314e01de0aa3d4e93cf61f866d)
identify two different shifts when written directly in the original
integer widths. At the upper exponent threshold neither of two
natural normalizations gives even the correct order.

### Log-log phase diagram

Fix a≥2, u=2^(−a), m=2^a−1, and a real ν. Use the hypotheses of
LIV–LV, in particular density 1/2 and the critical alphabet cap 2^a+1.
Let b → ∞ and let d be any integer copy count satisfying

    d log y = log b + ν log log b + O(1).

No monotonicity or convergence of the bounded rounding error is
required. All orders below hold for each common optimum V, with
constants allowed to depend on a, ν and the rounding bound.

* **First threshold**, y=2. The [exact order](FormalResearch/Discrete/FanDriftOnsetExact.lean) is

      V ≍ (b/log b) (log b)^max(0,u(ν+2)−1).

  Thus the enhancement above the ternary order starts for
  ν>2^a−2, not at the nominal coefficient ν=0.
* **Saturation threshold**, y the unique root in (1,2) of
  y^a=u(2+m y). Put γ=a−m y/(2+m y). The
  [second order](FormalResearch/Discrete/FanDriftExact.lean) is

      V ≍ [b/(log b)^2]^a times
           (log b)^(γ(ν+2))       if ν≤−2,
           (log log b)^a          if ν>−2.

  At ν=−2 the multiplier is exactly 1 in this expression, and
  **no** log-log factor is present. At d=⌊log b/log y⌋ the
  [two limits](FormalResearch/Discrete/FanDriftCritical.lean) are

      V / [b/(log b)^2]^a → ∞,         V / [b/log b]^a → 0.

  In particular having reached the terminal *exponent* need
  not mean having reached the terminal *order*.

### Proof map

For z=log b, t=log z, the [window lemma](FormalResearch/Discrete/FanDriftWindow.lean)
gives log L=z−t+O(1), log B=z−2t+O(1) and
q=(ν+2)t+O(1). Here L=b/(1+log b), B=L/d as before. It checks
q²≤d eventually using the elementary estimate (log z)²≤16√z
for z≥1. For y=2 apply the [maximum comparison](FormalResearch/Discrete/FanDriftOnsetLog.lean).
At the second root, the logarithm of the piecewise factor of LV
is [globally a-Lipschitz](FormalResearch/Discrete/FanDriftShape.lean) in q. Replacing q
by (ν+2)t therefore costs only a multiplicative constant, even
at the kink. If ν>−2, log(1+(ν+2)t)−log t is bounded, while
ν≤−2 uses the linear part exactly. Finally the
[integer sequence](FormalResearch/Discrete/FanDriftRounded.lean)
at ν=0 satisfies the hypotheses, and log z → ∞, log z/z → 0
give the stated strict separations.

### Checks

`python3 -B scripts/check_drift.py` tests 2,144 rounded
in-window profiles in 84-digit arithmetic, including 136 at
the onset coefficient and 160 at the upper boundary −2. It
uses exact integer indices b=2^(2^k) through their logarithms
and compares LV to LVI. These are numerical diagnostics only.

All 14 modules passed the pinned `lake build` (3,597 jobs),
`lake env lean FormalResearch/Audit.lean` (3,420 named checks: one
axiom-free, the rest within propext, Classical.choice and Quot.sound),
proof-token and import checks, and
`lake env leanchecker --fresh FormalResearch`. No priority claim.
