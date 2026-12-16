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
| Ordinary vs composable pattern counting | [#17](https://github.com/mingulov/impwaf/pull/17) | Not started |
| Positive indecomposable tensor square | [#18](https://github.com/mingulov/impwaf/pull/18), QUBIT_QUTRIT.md | Not started |
| Binary information combining | #18, ERASURE.md | Not started |
| Qubit capacity horizon | #18, QUANTUM_HORIZON.md | Not started |
| Fisher information and secret key | #18, FISHER_KEY.md | Not started |
| Secret key at rank ≤4 | #18, RANK_FOUR.md | Not started |

Initial lemma: FormalResearch.Discrete.positive_left_of_shortest_split captures only the local positive-score argument in linear.md (#15), not the full cut certificate, algorithm or complexity claim.

For each future proof record the original commit, exact declaration and statement mapping, missing lemmas, check results, and remaining gaps. Status: not started / counterexample / conditional / lemma checked / theorem checked / independently reviewed.

## A sharp distance theorem for every affine six-return orbit

Continuation of [the unrestricted order-729 obstruction](https://github.com/mingulov/formal-research/commit/f7aff7177f6c0b46f9ebbea6052d281416b9e94f).
Let K be any finite field of characteristic three. Take any six
distinct points S in K with power sums P₁=P₂=P₄=0. There is no
order restriction: [a seed forces |K|≥81](FormalResearch/Discrete/PackedBeamField.lean).
Use the inverse scale u≠0 and pretranslation v. For arbitrary
c in K and arbitrary G : K × K → K form the word

    D(u,v) = c + Σ_{s,t∈S; s≠t} G((v+s)/u, (v+t)/u).

**The minimum nonzero Hamming weight is exactly 30.** This is a
linear code on affine parameters, not on distinct unordered sets.
Taking G to indicate (0,1) and c=0 gives the 30 locations
(u,v)=(t−s,−s), one for each ordered pair in S. The lower bound
holds for arbitrary field weights, not only indicators. See
[sharp bound](FormalResearch/Discrete/PackedBeamExact.lean),
[centering invariance](FormalResearch/Discrete/PackedBeamShift.lean)
and [actual incidence](FormalResearch/Discrete/PackedBeamIncidence.lean).

### Any single ternary side symbol, without a degree bound

For f : K → F₃ take c=1 and G(a,b)=f(a)²−f(a)f(b).
The resulting word is precisely 1−(Σ f)², the indicator of a miss.
Thus each affine seed orbit is either detected everywhere or missed
at least 30 times when counting parameters. The theorem does **not**
assert that a single side symbol attains this distance. See
[packet identity](FormalResearch/Discrete/PackedBeamSquare.lean)
and [orbit dichotomy](FormalResearch/Discrete/PackedBeamScalar.lean).

Write q=3^k. Let B count ordered distinct six-tuples whose prefix
(X,X²,X⁴) and side symbol all sum to zero. Then

* Either B=0 or B≥4,320.
* If 4 divides k, **3B ≥ 2q(q−1)**. Every affine order-81
  subfield line alone contains at least 4,320 ordered misses.
* If 6 divides k, **2457B ≥ 100q(q−1)**. Every affine order-729
  subfield line alone contains at least 21,600 ordered misses.

These improve the previous unrestricted bounds by factors six and
thirty respectively. The argument first applies the fixed-seed
obstructions on a line. All 720 orderings are available for each
of the 30 parameters. The nonzero fifth power sum determines u⁵,
so at most five scales remain possible, and only one at order 729.
There is no nontrivial translation symmetry: translating the root
sextic by d and subtracting leaves a cubic with leading coefficient
2d³, which cannot vanish on six points unless d=0. Finally two
preimage coordinates recover the affine embedding of the line.
See [symmetries](FormalResearch/Discrete/PackedBeamSymmetry.lean),
[orderings](FormalResearch/Discrete/PackedBeamOrbit.lean),
[one line](FormalResearch/Discrete/PackedBeamLines.lean),
[encoding](FormalResearch/Discrete/PackedBeamEncoding.lean)
and [the prefix itself](FormalResearch/Discrete/PackedBeamCurve.lean).

### Why the distance is thirty

Translate S to the roots of X⁶+B₁X+C with B₁≠0. The root sextic
initially has only one other possible term, in X³, removable by
a cube root. Since P₀ through P₄ vanish and
P_{j+6}=−B₁P_{j+1}−CPⱼ, nonzero Pⱼ require
j=5m+6n with m≥1, n≥0.

For 0≤a<29 the word has vanishing mixed moments

    Σ_{u≠0,v} D(u,v) v^a u^b = 0

on a consecutive run of ⌊29/(a+1)⌋ exponents b. The start is
−9 for a=0, zero for a=1, −1 for a=2, three for a in
{8,13,14,19,20,24,25,26}, and one otherwise. For each ordered
pair put d=t−s and change variables u=rd, v=dry−s. Then G sees
(y,y+1/r), independent of the pair. It suffices to show

    Σ_{s≠t} (dL−s)^a d^b = 0

for all L. For nonnegative b expand in s,t. Each term vanishes
by a binomial coefficient or the support condition on Pⱼ;
a small kernel calculation checks the alternatives. Diagonal
subtraction matters only at b=0. For negative b at a=0, odd
reciprocal powers cancel by transposition, while the even ones
use d²(s+t)³=−B₁ and P₀ through P₄. The last case (a,b)=(2,−1)
pairs each summand with its transpose to get −(2L+1)(s+t).
See [support](FormalResearch/Discrete/PackedBeamHoles.lean),
[finite test](FormalResearch/Discrete/PackedBeamGate.lean),
[reciprocals](FormalResearch/Discrete/PackedBeamNegative.lean),
[exception](FormalResearch/Discrete/PackedBeamMirror.lean)
and [all mixed moments](FormalResearch/Discrete/PackedBeamTests.lean).

Choose the least a<29 for which some scale has nonzero
Σᵥ D(u,v)v^a. Interpolation on the support forces at least a+1
locations in each such scale. Applying the same argument to
the consecutive b-run forces more than ⌊29/(a+1)⌋ such scales.
If there is no such a, any nonzero scale slice itself has at
least 30 locations. See [interpolation](FormalResearch/Discrete/PackedBeamWeighted.lean)
and [two-dimensional bound](FormalResearch/Discrete/PackedBeamBound.lean).

### Checks

`python3 -B scripts/check_beam.py` examines all 144, 1,440 and
13,104 ordered chart seeds at orders 81, 729 and 6,561. It finds
one, two and nineteen affine classes respectively and checks
all 103 mixed tests (690 coefficients) on each class by direct
field arithmetic. It also evaluates a sample ternary function on
every affine parameter of each class at the first two orders.

Twenty-eight new modules passed the pinned `lake build` (2,955 jobs),
`lake env lean FormalResearch/Audit.lean` (1,242 named checks, two
axiom-free and the others within propext, Classical.choice, Quot.sound),
proof-token and import checks, and
`lake env leanchecker --fresh FormalResearch`. No claim of priority.

## No scalar check works on an order-729 affine copy

Continuation of [the order-729 quadratic curve](https://github.com/mingulov/formal-research/commit/13b682809bc7dd1ac47a129afcd19b6b3d9a1dee).
Here there is **no degree restriction**. In the order-729 field F
choose t³=t+1 and i²=−1. Set u=t⁴ and take the six distinct points

    S = {1, u, u³, u⁹, −i, i}.

Every ternary function f on F has a missed affine copy of this
**one fixed seed**: Σ f(z(s+v))=0 for some v and z≠0, the sum over
s in S. These points have vanishing first, second and fourth power
sums, as does each affine copy. More generally, when 6 divides k,
every affine order-729 line in the field of order q=3^k contains a
missed ordered distinct six-return. Thus for 4|k **or** 6|k,
at least two ternary side checks are necessary. At k=6 the
unrestricted minimum is now between two and three inclusive.
The argument does not assert the lower bound for all even k.

See [the seed obstruction](FormalResearch/Discrete/PackedArcRelations.lean),
[affine lines](FormalResearch/Discrete/PackedArcLine.lean),
[side widths](FormalResearch/Discrete/PackedArcArbitrary.lean)
and [counting](FormalResearch/Discrete/PackedArcCount.lean).
In particular, if 6|k the number B of missed ordered distinct
six-returns satisfies 7371 B ≥ 10 q(q−1): each of q(q−1)
parametrizations supplies 720 orderings, and at most 729·728
parametrizations give one fixed witness. The [encoding](FormalResearch/Discrete/PackedArcEncode.lean)
keeps just two preimage coordinates to recover the parametrization.

### Proof of the unrestricted obstruction

Identify ternary values with the prime field. Interpolate f−f(0)
as Σ cₘ X^m for 1≤m≤728. The support of c is closed under
multiplying m by 3 modulo 728, using 728 for the zero residue.
Write Pₐ=Σ s^a and

    Rₘ(v) = Σ (s+v)^m = Σₐ binom(m,a) Pₐ v^(m−a).

The moments Pₐ are in the prime field. In fact u³+u²=1, so the
Frobenius triple has a trace sequence of period dividing 13 with
recursion U(n+3)+U(n+2)=U(n). The last two entries have period
dividing four. The explicit ternary tables are checked against
these recursions and their initial terms.
See [recursions](FormalResearch/Discrete/PackedArcRecurrences.lean),
[seed](FormalResearch/Discrete/PackedArcRoots.lean),
[interpolation](FormalResearch/Discrete/PackedArcExpand.lean)
and [Frobenius support](FormalResearch/Discrete/PackedArcRead.lean).

If no copy is missed, (Σ cₘ z^m Rₘ(v))²=1 for every z≠0 and
every v. Projecting onto character y in z gives

    Σₘ cₘ cₙ Rₘ(v) Rₙ(v) = [728 | y],   n ≡ y−m mod 728.

Take y=h+d with 1≤h,d≤728 and 728≤y<1456. Multiply by
v^(728−h) and sum over **all** v, including zero. The right
side vanishes, even at h=728. For the ordinary terms only
m+n=h+d and a+b=d can contribute. This gives the coefficient

    Σₐ binom(m,a) binom(n,d−a) Pₐ P_{d−a}.

The exception m=n=728 is possible at y=728. Here R₇₂₈(v)
is the negative indicator of −v in S, so R₇₂₈²=−R₇₂₈.
At (h,d)=(723,5) this kills c₇₂₈ by itself: P₅≠0, whereas
every ordinary convolution starts at d≥10. See
[scale](FormalResearch/Discrete/PackedArcWeight.lean),
[translation](FormalResearch/Discrete/PackedArcOrdinary.lean),
[indicator](FormalResearch/Discrete/PackedArcIndicator.lean)
and [full product](FormalResearch/Discrete/PackedArcSpecial.lean).

For each subsequent row the only surviving pair and its transpose
are conjugate exponents. Their coefficient forces one product to
vanish, clearing a whole Frobenius orbit. To prune the checks,
at each power r of three a contributing pair must satisfy

    ⌊m/r⌋+⌊n/r⌋ ≤ ⌊h/r⌋+⌊d/r⌋

by absence of carries in both binomial coefficients. This is
only a time saving, not an added assumption. The 78 pivots
leave no surviving complementary pair m+n≡0 modulo 728,
contradicting the character y=728. See
[carry test](FormalResearch/Discrete/PackedArcCarry.lean),
[soundness](FormalResearch/Discrete/PackedArcNormal.lean),
[one step](FormalResearch/Discrete/PackedArcStep.lean),
[first block](FormalResearch/Discrete/PackedArcBlock6.lean)
and [last contradiction](FormalResearch/Discrete/PackedArcLast.lean).

### Checks

`python3 -B scripts/check_arc.py` independently builds the field,
ordinary Pascal rows and direct translation coefficients, **without**
the carry test. It checks all 30,160 active ordered pair entries of
the 78 pivots. They remove 435 exponents: precisely those of ternary
digit sum at least six. The proof does not rely on this script.

Thirty-one new modules passed the pinned `lake build` (2,927 jobs),
`lake env lean FormalResearch/Audit.lean` (1,177 named checks, two
axiom-free and the others within propext, Classical.choice, Quot.sound),
proof-token and import checks, and
`lake env leanchecker --fresh FormalResearch`. No claim of priority.

## The exact quadratic six-return curve at order 729

Continuation of [the quadratic image theorem](https://github.com/mingulov/formal-research/commit/e78201ac19252da96e9b77b15a09507ef700e591).
Let K have order 729 and H be its order-27 subfield. Consider all
2·729·728·720 ordered distinct six-tuples x whose power sums at
1, 2 and 4 vanish. A side packet consists of t ternary functions
of additive degree at most two. It misses x if all t sums vanish.

**The minimum fraction missed**, at every width, is

    width                 0      1      2     ≥3
    misses per 728      728    188     32      0

For a scalar packet there are exactly **19,683** distinct vectors
of aggregates indexed by all x. Exactly **728** are optimal, and
every other vector misses at least 224/728. The optimal vectors
are precisely the signed aggregates of

    v ↦ −Tr_K((c v)^10 + (c v)^28),    c ≠ 0.

This classifies the aggregate vectors, not the original functions
modulo only affine perturbations. See
[all widths](FormalResearch/Discrete/PackedPeakWidths.lean),
[scalar classification](FormalResearch/Discrete/PackedPeakSelector.lean)
and [exact counts](FormalResearch/Discrete/PackedPeakNumber.lean).

### A common scale law

Write Pⱼ for the j-th power sum. In the six-return chart with scale z
and parameter t, u=t⁹−t is nonzero and

    P₁₀ = −z^10 u⁴,     P₂₈ = z^28 u^84.

Put ε=u^364 and λ=z u^146, multiplying λ by a square root of −1
if ε=−1. Then P₁₀=−ε λ^10 and P₂₈=ε λ^28. By the quadratic
band argument and Frobenius symmetry, every scalar aggregate is
Tr_K(−A P₁₀+B P₂₈) with a unique (A,B) in K × H. Conversely
every pair occurs. Thus on replacing x by y x the aggregate is
ε Q(λ y) with

    Q(w)=Tr_K(A w^10 + B w^28).

The sign and scale change apply to **all** coordinates simultaneously.
If D is the number of common zeros including w=0, the fraction
missed is exactly (D−1)/728. See
[chart](FormalResearch/Discrete/PackedPeakMoment.lean),
[signs](FormalResearch/Discrete/PackedPeakSigns.lean),
[normal form](FormalResearch/Discrete/PackedPeakReduce.lean),
[scale law](FormalResearch/Discrete/PackedPeakAll.lean)
and [uniqueness](FormalResearch/Discrete/PackedPeakUnique.lean).

### The scalar gap and the two-check obstruction

Let ρ be the polar radical size, and n,2u,2v the fiber sizes at
0,1,−1. The latter two sizes are even by negation. Counting
collisions by differences gives

    3(n²+4u²+4v²)=729²+2·729ρ,
    ((729−3n)/2)²+3(u−v)²=729ρ.

Dividing the second norm equation by 9 three times shows that
ρ≤3 implies n≥225. For n<225 choose two independent radical
elements, normalizing the first to 1 by a change of scale. Call
the normalized coefficients U,V and the second element y. Since n<225 the form is nonzero. Then
the radical polynomial U X⁹−V X²⁷+U^81 X^81 vanishes at 1
and y. The first root gives U in H and V=U+U³. For the second,
w=y²⁷−y⁹ is nonzero and (Uw)²=1. Hence w and y lie in H and
Tr_H(w)=0. This gives (U,V)=±(c^10,−c^28)
with c=w⁹. Undoing the scale gives the same signed family.
Equivalently A^28=B^10≠0: for each of 26 nonzero choices of B
there are 28 choices of A. See
[descent](FormalResearch/Discrete/PackedPeakDescent.lean),
[second root](FormalResearch/Discrete/PackedPeakDifference.lean),
[signed orbit](FormalResearch/Discrete/PackedPeakOrbit.lean),
[norm criterion](FormalResearch/Discrete/PackedPeakNorm.lean)
and [gap](FormalResearch/Discrete/PackedPeakGap.lean).

The optimal directions form a projective cap. If pairs (A,B),
(C,D) and their sum are optimal, put x=C/A and y=D/B. Then
x+x²⁷=y+y⁹ and x x²⁷=y y⁹, forcing x=y=±1.
For any two scalar forms, the four zero counts of the forms,
their sum and their difference therefore total at least
2·189+2·225=828 (a zero form alone has 729 zeros).
The same total equals 729+3 times the joint zero count, giving
at least 33 simultaneous zeros. See
[cap](FormalResearch/Discrete/PackedPeakCap.lean),
[four directions](FormalResearch/Discrete/PackedPeakLines.lean)
and [joint bound](FormalResearch/Discrete/PackedPeakPair.lean).

### Attainment

Take Q₀(w)=Tr_K(w^10−w^28), and use Q₀(w), Q₀(c w) with
c=t+t²+i t, t³=t+1 and i²=−1. Write
w=u+v t+a t²+i(b+r t+d t²) in ternary coordinates.
After an invertible affine change (u,v)↦(X,Y) for fixed a,b,r,d,
the two forms are

    a²+r²−bd,     X²+Y²+C(C+b),    C=a+r+d.

Of 81 choices of a,b,r,d, 21 give a zero of the first form;
17 of these have C(C+b)=0. This gives 21·9=189 and
17·1+4·4=33 zeros respectively. At width three simply take the
coordinates of the norm v^28, since P₂₈ never vanishes. See
[coordinates](FormalResearch/Discrete/PackedPeakTwo.lean),
[small counts](FormalResearch/Discrete/PackedPeakSmall.lean),
[witness](FormalResearch/Discrete/PackedPeakWitness.lean)
and [width three](FormalResearch/Discrete/PackedPeakThree.lean).

### Checks

`python3 -B scripts/check_peak.py` independently tests 1,440
normalized chart seeds and the complete scalar coefficient space.
It also counts intersections for all 66,066 unordered pairs of
distinct optimal projective directions. The **computed** distributions
including the zero scale are

    scalar zeros       189    225    243    261   729
    profiles           728   4758   6552   7644     1
    joint zeros         33     39     45     51    57
    direction pairs   1092   6552  20202  21840 16380

The complete histograms are not needed for the Lean proofs.
Thirty-six new modules passed the pinned `lake build` (2,896 jobs),
`lake env lean FormalResearch/Audit.lean` (1,113 named checks, two
axiom-free and the others within propext, Classical.choice, Quot.sound),
proof-token and import checks, and
`lake env leanchecker --fresh FormalResearch`. No claim of priority.

## The sharp threshold for quadratic scale images

Continuation of [the cubic profile theorem](https://github.com/mingulov/formal-research/commit/432274030a09ab69e89aa9ba6627243d80b3828a).
Let K have order q=3^k. Fix a length-3ℓ list x satisfying the prefix:
the power sums through 3ℓ−2 vanish. Repetitions are allowed unless
specified otherwise. Suppose further that

    Σᵢ xᵢ^(3^j+1) = 0   for 0 ≤ j < s.

This is automatic if 3^j+3 ≤ 3ℓ throughout that range. Let f be any
t ternary checks of additive degree at most two, and put
G(z)=Σᵢ f(z xᵢ), R=3^s and M=3^t. The count D(b) below includes z=0.

* Every b compatible with all homogeneous linear relations on G
  has D(b) ≥ q(R+1−M)/(MR) preimages. **At t≤s, the image is its
  whole linear span**, although G is quadratic.
* At arbitrary width, if the image spans the output space, then
  M R² Σ D(b)² ≤ q²(R²+M−1), hence the image has size at least
  M R²/(R²+M−1). In particular, **at t=s+1 at most eight points
  can be missing**.
* At s≥2 and 2(3ℓ−1)=R+1, over **every proper finite extension**
  of the order-R² field, a distinct returning list and a width-(s+1)
  packet exist whose image has full span but misses exactly two points.
  So the width for guaranteed closure is sharp. The maximum number of
  missing points at the next width is not determined here.

See [fiber bound](FormalResearch/Discrete/PackedStripVector.lean),
[span theorem](FormalResearch/Discrete/PackedStripImage.lean),
[second moment](FormalResearch/Discrete/PackedStripEnergy.lean),
[support](FormalResearch/Discrete/PackedStripSupport.lean),
[threshold](FormalResearch/Discrete/PackedStripEdge.lean) and
[two versus eight](FormalResearch/Discrete/PackedStripCliff.lean).

### Misses on actual ordered distinct returns

A miss means that all side checks sum to zero. Multiplication by a
nonzero scalar permutes the ordered distinct returns. Therefore the
zero-target bound gives a global miss fraction of at least

    (q(R+1−M)−MR) / (MR(q−1))

when such returns exist and the gap is automatic. In particular with
the X,X²,X⁴ prefix at even k, among 2q(q−1)(q−9) ordered six-returns
one scalar quadratic misses at least **2q(q−9)(7q−27)/27**.
The fraction tends to at least 7/27 and the bound is sharp at q=81.
See [double counting](FormalResearch/Discrete/PackedStripOrbit.lean),
[global inequality](FormalResearch/Discrete/PackedStripBound.lean)
and [the six-term case](FormalResearch/Discrete/PackedStripSix.lean).

At s≥2, 2(3ℓ−1)=R+1 and **q=R²**, this becomes the sharp fraction

    (3^(s−t)−1) / (3^s−1)     for every 0≤t≤s.

For any width, all the target counts of any distinct return satisfy

    D(b)+R · [b=0] = (R+1) · |{a : B(a)=b}|,

with the **same** unique additive factor B on the order-R fixed
field from the norm theorem. At t≤s, a packet minimizes the total
number of misses iff B is onto. Truncating a safe width-s packet
attains every optimum. Indeed Σ xᵢ^(R+1) is nonzero, so before
applying B the scale map is a nonzero multiple of the norm. Each
nonzero fiber has exactly R+1 points by the polynomial degree bound
and counting. The family of distinct returns is nonempty.
See [fiber formula](FormalResearch/Discrete/PackedStripSpectrum.lean),
[existence](FormalResearch/Discrete/PackedStripMinimum.lean) and
[sharp global result](FormalResearch/Discrete/PackedStripFamily.lean).

### Argument

Represent a scalar polar form by T(L(z) w), with T any fixed nonzero
additive functional and L a linearized polynomial. In the scale
aggregate, its j-th coefficient is multiplied by Σ xᵢ^(3^j+1).
Frobenius symmetry leaves only s≤j≤k−s. Unless the form vanishes,
extracting the 3^s power leaves degree at most 3^(k−2s); the radical
has size ρ≤q/R². If the polar form vanishes then the scalar
aggregate is additive and even, hence zero.
See [representation](FormalResearch/Discrete/PackedStripPair.lean),
[band](FormalResearch/Discrete/PackedStripBand.lean),
[polynomial bound](FormalResearch/Discrete/PackedStripPoly.lean)
and [radical](FormalResearch/Discrete/PackedStripPolar.lean).

For a nonzero scalar projection with fiber sizes N₀,N₁,N₂,
count collisions by differences. Off the radical, the difference
function is nonconstant affine and takes zero exactly q/3 times.
Thus 3 Σ Nᵢ² ≤ q²+2qρ, giving 3R Nᵢ ≥ (R−2)q. Summing over
all scalar projections, including the trivial one separately, gives
the simultaneous target bound. The analogous sum of collision counts
gives the second moment and Cauchy–Schwarz gives the support bound.
See [collisions](FormalResearch/Discrete/PackedStripPairs.lean),
[scalar estimate](FormalResearch/Discrete/PackedStripBalance.lean)
and [transform](FormalResearch/Discrete/PackedStripCollision.lean).

For sharpness beyond the threshold, embed a distinct base-field return
in the larger field and split a scale z=a+w into its projection onto
the base and the complementary kernel. Use a safe norm packet on a
and one transverse coordinate from a^R w. At any nonzero tail value
the first coordinate can be arbitrary. Over the zero tail only zero
is possible. See [splitting](FormalResearch/Discrete/PackedStripSplit.lean),
[twist](FormalResearch/Discrete/PackedStripTwist.lean) and
[exact image](FormalResearch/Discrete/PackedStripHoles.lean).

### Checks

`python3 -B scripts/check_strip.py` computes the quadratic monomial
aggregate vectors on seed orbits, enumerates all output projections
through width s at s=2,3, and checks the exact counts. At s=3 and
width 3 there are 11,232 optimizers among 19,683 profiles. At order
6,561 the explicit width-three extension has zero fiber 81, twenty-four
fibers of size 270, and two holes. On a separate order-729 **six-term**
seed, the scalar aggregate rank is 9; direct enumeration gives

    scales reading zero   189   225   243   261   729
    scalar profiles       728  4758  6552  7644     1

This last computation is for one seed, not used as a proof of
optimality across all returns.

Thirty-three modules passed the pinned `lake build` (2,860 jobs),
`lake env lean FormalResearch/Audit.lean` (1,004 named checks, two
axiom-free and all others within propext, Classical.choice, Quot.sound),
proof-token and import checks, and
`lake env leanchecker --fresh FormalResearch`. No claim of priority.

## Exactly 32 optimal cubic aggregate profiles at order 81

Continuation of [the unrestricted obstruction](https://github.com/mingulov/formal-research/commit/bb30bc353ce1ec35f144284cda49e66ee4994215).
Use the same **X, X², X⁴** prefix and just **one** ternary symbol f.
Count the six-element sets with zero prefix sum on which Σf also
vanishes. There are 1,296 candidate sets. Degrees below mean additive
degree (all differences of order d+1 vanish).

* At degree at most two, the miss count is **324 or 1,296**.
  Both occur.
* At degree at most three, the miss count is **81 or at least 324**.
  Every check below 324 has exactly the same aggregate vector, up
  to sign, as one of the 16 trace selectors
  fₐ(X)=Tr(X⁵/a + X¹⁰/a²), a¹⁶=1. Conversely every such vector
  gives 81 misses, precisely the entire class with fifth sum a.

The two signs differ, and different a give different zero sets. Thus
there are exactly **32 optimal vectors** of aggregate values, not just
32 functions. The optimum improves by a factor of four, with no
intermediate value. We do not assert that arbitrary functions have
the same minimum. Lean counts **ordered** distinct inputs: multiply the
numbers of sets by 720.

See [exact optima and gap](FormalResearch/Discrete/PackedDefectGap.lean),
[classification](FormalResearch/Discrete/PackedDefectClassify.lean) and
[the original ordered predicate](FormalResearch/Discrete/PackedDefectCount.lean).

### Recovering the center

Write S for zero and the five fifth roots of unity. The returns are
uniquely v−a¹³S up to ordering, for arbitrary v and a¹⁶=1. Indeed their
fifth and eighth sums are a and −av³. Those recover a and v, and the
earlier count proves that the parametrization is onto.
See [the two moments](FormalResearch/Discrete/PackedDefectSeed.lean) and
[bijection](FormalResearch/Discrete/PackedDefectChart.lean).

### Why the gap is so large

Let Hₐ(v) be the aggregate at center v. At **each prescribed center**,
the number of slopes with Hₐ(v)=0 is 1 modulo 3. The function
z↦(Σ_{s∈S} f(v+zs))² has degree at most 6, strictly below 2·4.
Its sum over z therefore vanishes. At z=0 its value is zero; elsewhere
it reads the nonzero indicator of H, each slope counted five times.
See [the congruence](FormalResearch/Discrete/PackedDefectColumns.lean).

Every translation difference Hₐ(v+w)−Hₐ(v) equals B_w(−a²) for
an additive map on the order-nine fixed field. This follows from
the earlier quadratic factorization applied to the difference of f.
If any difference is nonzero, at least 12 slopes see that direction.
Each then has exactly 27 missed centers. Otherwise H is independent
of v and we miss whole classes of 81. The congruence finishes the
gap proof. For a quadratic f, H itself is a single such norm test.
See [translation](FormalResearch/Discrete/PackedDefectShift.lean),
[quarter bound](FormalResearch/Discrete/PackedDefectMove.lean),
[constant case](FormalResearch/Discrete/PackedDefectStatic.lean) and
[quadratic dichotomy](FormalResearch/Discrete/PackedDefectQuadratic.lean).

### Why even the nonzero entries are forced

Compare two optimal profiles with the same missed class a. They are
independent of the center; change sign to agree at −a. For either
profile H, the even part H(b)+H(−b) factors through −b² since even
cubics are quadratic. It vanishes on four slopes. Its odd counterpart
H(b)−H(−b) is nonzero on those four slopes and on ±a, nowhere else.

If the two even parts differ, their zero sets are disjoint: they are
different projective tests on a two-dimensional space. Then the
difference of the odd parts is nonzero on exactly eight slopes. But
its squared sum must vanish in the ternary field by the same
low-degree argument. Thus the even parts agree. The two original
profiles can now differ only on the four zero slopes of this common
even part. The number of disagreements is a multiple of three, and
they occur in opposite pairs. There are none.
See [projective count](FormalResearch/Discrete/PackedDefectDisjoint.lean),
[even-part agreement](FormalResearch/Discrete/PackedDefectCommon.lean)
and [uniqueness](FormalResearch/Discrete/PackedDefectUnique.lean).

### Independent finite check

`python3 -B scripts/check_defect.py` starts from the six-subsets
enumerated by matching triples in the original prefix. On all 31
reduced monomials of degree at most three, the aggregate map has rank
14. Its constant and translation parts have ranks 6 and 8, so the
two projections vary independently. Grouping by zero masks gives
the following exhaustive diagnostic for **distinct aggregate vectors**:

    misses       81    324    405      432     486  567   648 810 1296
    vectors      32  52200  69120  4548960  103680  320  8640  16    1

The histogram is a separate computation. Lean proves the two optima,
the gap and signed classification without enumerating these 3¹⁴ vectors.

Nineteen modules passed the pinned `lake build` (2,827 jobs),
`lake env lean FormalResearch/Audit.lean` (920 named checks, two
axiom-free, others within propext, Classical.choice, Quot.sound),
proof-token and import checks, and
`lake env leanchecker --fresh FormalResearch`. No claim of priority.

## No scalar check works at order 81, with no degree bound

Continuation of [the six-point classification](https://github.com/mingulov/formal-research/commit/376d2051da49c0b2a026fd6a18a6e9cf746123ca).
Keep the prefix **X, X², X⁴** on K of order q=3^k. A check misses
a return if its values sum to zero on a list of six distinct inputs
whose prefix sum vanishes.

* At **q=81**, the minimum side width is exactly **two ternary
  symbols**, even for completely arbitrary functions. The earlier
  quadratic construction attains the bound.
* Whenever **4 divides k**, every ternary scalar function misses a
  return on **every affine copy of the 81-element subfield**. In total
  it misses at least **q(q−1)/9 ordered** distinct returns.
* At q=81 the 16 classes of fifth moments are individually essential.
  For each a satisfying a¹⁶=1 there is a cubic scalar whose misses are
  **exactly** the returns with fifth moment a. Using any two different
  selectors gives another optimal encoding, outside the earlier
  quadratic classification.

See [the width theorem](FormalResearch/Discrete/PackedPivotArbitrary.lean),
[affine lines](FormalResearch/Discrete/PackedPivotLine.lean),
[count](FormalResearch/Discrete/PackedPivotCount.lean),
[necessity of all classes](FormalResearch/Discrete/PackedPivotComplete.lean)
and [cubic pair](FormalResearch/Discrete/PackedPivotPair.lean).
The count uses all embeddings v↦Av+B with A≠0 and all 720 orders
of a missed set in each. Remember the two distinct subfield coordinates
of the first two points to reconstruct A and B: multiplicity is at
most 81·80. It is a lower bound, not an exact count.

### Eleven coefficient identities suffice

Work over order 81. Write the function minus its value at zero as
Σ cₘ Xᵐ (1≤m≤80). Since its cube is itself, nonzero coefficients are
closed under multiplying the index by 3 modulo 80. Put S equal to zero
together with the fifth roots of unity. Each z(v+S), z≠0, is a distinct
six-point return. Its aggregate is

    H(v,z) = −Σ cₘ zᵐ Pₘ(v),
    Pₘ(v) = Σ_{1≤5a≤m} binom(m,5a) v^(m−5a).

If there were no miss, H²=1 for every v and nonzero z. Read the
z-character y=h+5d modulo 80 and sum against v^(80−h), 1≤h<80.
The resulting zero relation contains only products cᵢ cⱼ with
i+j≡y mod 80. Up to a common sign their coefficients are

    Σ_{1≤a,b≤16; a+b≡d mod 16} binom(i,5a) binom(j,5b) mod 3.

Eleven choices leave just one product, up to swapping factors, at
each stage. The two indices are in the same Frobenius orbit. Thus
one whole orbit vanishes per step, represented successively by
80, 78, 75, 79, 69, 76, 67, 70, 60, 58, 40. At v=0 the trivial
character of H² is now zero, contradicting 1.
See [expansion](FormalResearch/Discrete/PackedPivotExpand.lean),
[orbit sum](FormalResearch/Discrete/PackedPivotRow.lean),
[weighted product](FormalResearch/Discrete/PackedPivotProduct.lean),
[relations](FormalResearch/Discrete/PackedPivotRelations.lean) and
[kernel-checked eliminations](FormalResearch/Discrete/PackedPivotClear.lean).

### Sharpness by slope

Use the absolute trace to the prime field and take
fₐ(X)=Tr(X⁵/a + X¹⁰/a²). For y equal to the fifth sum divided by a,
the earlier doubled-moment identity gives aggregate Tr(y−y²).
On y¹⁶=1 this vanishes iff y=1, by separating y⁸=1 and y⁸=−1.
The check has **exactly** additive degree three: a quadratic has
equal aggregates on x and −x for every return, while this check can
separate them. See [trace identity](FormalResearch/Discrete/PackedPivotTrace.lean)
and [selectors](FormalResearch/Discrete/PackedPivotChoose.lean).

### Reproduction

`python3 -B scripts/check_pivot.py` verifies the eliminations by
integer binomial arithmetic and checks all 16 selectors on 1,296
distinct sets in an independent finite-field implementation. Each
selector misses 81 sets. No enumeration of 3^81 functions is needed.

Twenty modules passed the pinned `lake build` (2,808 jobs),
`lake env lean FormalResearch/Audit.lean` (875 named checks,
two axiom-free, others within propext, Classical.choice, Quot.sound),
proof-token and import checks, and
`lake env leanchecker --fresh FormalResearch`.
No priority claim or general optimum asserted for larger fields.

## Exactly which six-point returns occur?

Continuation of [the prefix obstruction](https://github.com/mingulov/formal-research/commit/08b449fc18a4592c5d57d484f81f1f974fe6eabd).
Let K have order q=3^k with k≥1. Keep the existing prefix
**X, X², X⁴**, in any ternary coordinates (ℓ=2). Safety means
that no six distinct inputs sum to zero after encoding.

* In **odd** k or k=2 the prefix alone is safe.
* In k=4 a linear projection of **X⁵** needs exactly **two**
  ternary symbols. The same minimum holds for arbitrary checks
  of additive degree at most two.
* In **every even k≥6**, a linear projection of **X⁵** must be
  injective, so it needs **k** symbols. In contrast, the exact
  minimum among arbitrary checks of degree at most two is
  **k/2**; a projection of **X¹⁰** works. No number of affine
  checks suffices.

See [the twofold gap](FormalResearch/Discrete/PackedSixWidth.lean),
[injectivity iff safety](FormalResearch/Discrete/PackedSixSlope.lean),
[the exceptional two-symbol construction](FormalResearch/Discrete/PackedSixRank.lean)
and [the mixed-degree budget](FormalResearch/Discrete/PackedSixBudget.lean).
The last budget, k≤Σ_{dᵢ≥2} dᵢ, applies at **any** length
admitting one distinct prefix return, not just lengths with
compatible root-of-unity orbits. Scale that one return by z.
Affine readings sum to zero and other aggregates cost at most
dᵢ degrees each. Only z=0 can be a simultaneous zero in a safe
encoding. The earlier Chevalley–Warning argument gives the claim.

### A bijection, not an asymptotic estimate

For even k, choose v,z,i,t in K with z≠0, i²=−1 and t⁹≠t.
All **ordered, distinct** prefix returns occur **exactly once** as
v plus z times the following list, where h=1+t⁴, c=t+t³ and
w=i(t−t³):

    (1, t⁴, h+c, h−c, w, −w).

The fifth power sum is −z⁵(t⁹−t)². In particular there are
**2q(q−1)(q−9)** such ordered returns: 933,120 orders or 1,296
sets at q=81. There are none in odd k by the earlier signed-pair
obstruction. Repeated entries are excluded from this count.

Proof: translate the last pair to w,−w. The remaining entries
are A,B,A+B+c,A+B−c by the linear test. Split c=C+D and
w=i(C−D). The quadratic and quartic equations become

    AB=CD,    C⁴+D⁴=A³B+AB³.

Hence (C³−A²D)(D³−A²C)=0. Distinctness excludes A=0.
Exchanging C,D negates i, so take C³=A²D. Then z=A,
t=C/A and D=At³. Both choices would imply t⁹=t.
See [the frame](FormalResearch/Discrete/PackedSixFrame.lean),
[fifth moment](FormalResearch/Discrete/PackedSixSeed.lean),
[centering](FormalResearch/Discrete/PackedSixCenter.lean),
[coverage](FormalResearch/Discrete/PackedSixCover.lean),
[uniqueness](FormalResearch/Discrete/PackedSixUnique.lean),
[bijection](FormalResearch/Discrete/PackedSixCount.lean) and
[the original prefix count](FormalResearch/Discrete/PackedSixPrefix.lean).

### Why the projection cost jumps

Over order 81, nonzero fifth sums are exactly the **sixteenth
roots of unity**. Indeed u=t⁹−t satisfies u⁹=−u; conversely a
scaled fifth-root orbit together with zero supplies each value.
Project modulo a primitive multiple of the image of t↦t⁹−t.
The kernel misses all sixteenth roots; the previous quadratic
bound applied to tenth powers rules out a single linear reading.
See [the exact set](FormalResearch/Discrete/PackedSixFour.lean).

For every j≥0 the alternating determinant

    u v^(3^j) − u^(3^j) v

is onto K **iff k does not divide 2j**. Necessity follows by
raising to 3^j when k divides 2j. Otherwise the image of
T↦T^(3^j)−T has codimension at most gcd(k,j)<k/2. Prescribing
y here, it therefore costs fewer than k/2 quadratic readings to
force y·x^(3^j+1) into this image; some x≠0 works. Dividing
through by the power gives the determinant. See [fixed-point and
rank bound](FormalResearch/Discrete/PackedSixFixed.lean) and
[the surjectivity criterion](FormalResearch/Discrete/PackedSixDeterminant.lean).

For even k≥6 use j=2 and y=α⁻² for any α≠0. Take
t⁹−t=α⁻²x¹⁰ and z=−α/x⁴. This gives fifth moment α even
with an arbitrary prescribed first point.

### Independent checks

`python3 -B scripts/check_six.py` enumerates distinct six-subsets by
matching triples at q=3,9,27,81. At 81 all 11,520 distinct chart
outputs with first coordinate zero match the independent enumeration
and fifth moments. It also checks every normalized seed at 729 and
6,561, with all nonzero slopes represented after scaling. At 6,561
the five multiplicative classes receive unequal seed counts:
1,584 in the fifth powers, 2,880 in each other class.

Fourteen modules passed the pinned `lake build` (2,788 jobs),
`lake env lean FormalResearch/Audit.lean` (816 named checks,
one axiom-free, others within propext, Classical.choice, Quot.sound),
proof-token and import checks, and
`lake env leanchecker --fresh FormalResearch`.
No claim of priority or of an unrestricted optimum at large k.

## Lifting degree obstructions through ternary fibres

Continuation of [the side-check classification](https://github.com/mingulov/formal-research/commit/c73d49010291ceac7ac430fa7e009fcfa61c7d20).
Keep the same prefix and allow arbitrary ternary side functions in the
sense of [SideSafe](FormalResearch/Discrete/PackedTraceOrbit.lean).
The obstruction now applies even when the relevant order at the tested
length **does not** act on the field. Also, the earlier nonsemiprimitive
obstruction has **no converse**, even at compatible orders.

Write K for the field of order 3^k. In the next three examples, degree
means additive degree, and the minimum degree is taken over **all** widths.

* At ℓ=3^a and k>a the exact minimum degree is 2a+2. A repair
  with t symbols of degree at most 2a+3 requires k≤a+2t.
* At ℓ=2·3^a, 4 dividing k and 4a<k, the exact minimum degree
  is 2a+2 and k/2 symbols suffice. At this degree k≤4a+2t.
  In particular **ℓ=6** and any positive multiple k of 16 has
  3ℓ−1=17 dividing **both** 3^k−1 and 3^8+1. Yet no number of
  cubic checks can be safe. Degree four works.
* At ℓ=4·3^a, 5 dividing k and 5a<k, the minimum is 2a+3;
  k symbols suffice.

See [the three towers and the counterexample](FormalResearch/Discrete/PackedTowerExamples.lean),
[general attainment](FormalResearch/Discrete/PackedTowerAttain.lean) and
[the width and obstruction theorems](FormalResearch/Discrete/PackedTowerLower.lean).
No claim of sharp width in general.

### Mixed degrees and arbitrary base lengths

Let ℓ=3^a L, b=3L−1, with b dividing 3^r−1 for some positive
r dividing k. For each side function of degree at most dᵢ:

1. Subtract 2a, stopping at zero. For even b round this down
   again to an even integer.
2. Replace a remaining 1 by 0. If b divides no 3^j+1 for j≥0,
   also replace a remaining 2 by 0.

With cᵢ the resulting costs, **k≤ar+Σcᵢ**. See
[tower_bound](FormalResearch/Discrete/PackedTowerCost.lean),
[towerCost](FormalResearch/Discrete/PackedTowerPrice.lean) and
[the packet budget](FormalResearch/Discrete/PackedTowerBudget.lean).
Taking a=0 recovers the quadratic obstructions. The lower bounds above
come from base lengths L=1,2,4 with r=1,4,5 respectively. For the upper
bounds the missing power exponent changes by e↦3e+2 in each lift,
and the doubled exponent by e↦3e+4. Either costs just two additional
degrees. Use the full missing power at L=4 and the doubled power at
L=1,2. See [tower_power](FormalResearch/Discrete/PackedTowerPower.lean).

### Descent proof

* A collection passing the first n−1 moment tests lifts to a collection
  passing the first 3n−1 by taking all three preimages of each y under
  X³−X, provided they exist. The moments of a fibre satisfy
  M₀=M₁=0, M₂=−1 and Mⱼ₊₃=Mⱼ₊₁+yMⱼ. Common nonzero scaling
  is harmless. See [fibres](FormalResearch/Discrete/PackedTowerFiber.lean)
  and [the weighted recurrence](FormalResearch/Discrete/PackedTowerMoment.lean).
* At each descent choose the common scale c≠0 in the kernel of all
  earlier pointwise restrictions. Add one linear condition for membership
  in the image of X³−X. With R a linear section there, the other conditions
  are the previous ones on cR(y), hence hold on c(R(y)+{0,1,−1}).
  The sum of a side check over this triple is a second difference, so
  loses two degrees. See [section](FormalResearch/Discrete/PackedTowerSection.lean),
  [restricted safety](FormalResearch/Discrete/PackedTowerShield.lean),
  [one step](FormalResearch/Discrete/PackedTowerStep.lean) and
  [iteration](FormalResearch/Discrete/PackedTowerIterate.lean).
* On the base orbit (zero and the b-th roots of unity times z) each
  of the a pointwise conditions costs just r linear tests on z:
  impose it on a basis of the r-dimensional subfield times z. The side
  sums are invariant under the root-of-unity action; reflection and the
  earlier Frobenius argument give the stated discounts. Only z=0
  can be a common zero, so Chevalley–Warning gives the bound.
  See [basis tests](FormalResearch/Discrete/PackedTowerChart.lean)
  and [the combined budget](FormalResearch/Discrete/PackedTowerJoin.lean).

### Exact checks

Run `python3 -B scripts/check_tower.py`. Over F₃[T]/Φ₁₇ the ordinary
17th-root list is detectable by a quadratic. A different list of 18
distinct points, built by lifting a scaled fifth-root list with zero,
passes the prefix and all 969 monomial readings through degree three.
65 quartic readings detect it. The script also checks 3-, 9-, 27- and
81-point flats and 1,408 pairs of exponent recurrences.

Fifteen modules passed the pinned `lake build` (2,774 jobs),
`lake env lean FormalResearch/Audit.lean` (760 named checks, one
axiom-free, all others within propext, Classical.choice, Quot.sound),
token and import checks, and `lake env leanchecker --fresh FormalResearch`.
The arithmetic checks are not premises. No priority claim or new
hypergraph exponent bound from these obstructions.

## Classifying quadratic checks: the norm is forced

Continuation of [the output lower bound and obstruction](https://github.com/mingulov/formal-research/commit/5a3b51045b6a262a6e118271ab872f07434214d7).
In this section s≥2, K has order 3^(2s), 2(3ℓ−1)=3^s+1,
and hence ℓ=(3^(s−1)+1)/2. Here k=2j in the previous
construction, with j=s. No necessity claim on other field sizes. Write U for the additive group
of the fixed field, N(x)=x^(3^s+1) in U, and P(x) for the
old prefix: all powers up to 3ℓ−2 except multiples of three,
expanded over the prime field. The first cases are six points
over F₈₁ and fifteen over F₇₂₉.

For any t ternary functions f of additive degree at most two,
there is a **unique** additive B : U → F₃^t satisfying

    Σ f(xᵢ) = B(Σ N(xᵢ))

on every 3ℓ-list with ΣP(xᵢ)=0. The encoding (P,f) excludes
all distinct such returns **iff B is injective**. More strongly,
there is an additive L on the prefix with the pointwise identity

    f(x) = f(0) + L(P(x)) + B(N(x)).

Only B is asserted unique. In optimal width t=s, safety is
equivalent to this form with B an additive isomorphism. Thus
two optimal safe quadratic checks differ by an output
automorphism, an additive function of the existing prefix,
and a constant. This is a characterization **within the
quadratic class**; composing arbitrary L with P need not be
quadratic. See [the factor and safety criterion](FormalResearch/Discrete/PackedNormRigidity.lean),
[pointwise splitting](FormalResearch/Discrete/PackedNormSplit.lean)
and [norm_normal_form and norm_shear](FormalResearch/Discrete/PackedNormShear.lean).

A further consequence concerns **all lengths**, not just the
length used to define safety. For any safe quadratic checks of
any width and any list length divisible by three, the complete
encoding returns iff ΣP(xᵢ)=0 and ΣN(xᵢ)=0. Thus even redundant
safe quadratic readings cannot reject any extra lists at these
lengths. See [norm_return and norm_all_lengths](FormalResearch/Discrete/PackedNormAll.lean).
This concerns the specified field, prefix and degree restriction;
it does not characterize arbitrary trigger distributions.

### Why only the norm survives

1. Every additive K-valued map on K is a sum of scaled Frobenius
   powers indexed by 0,…,2s−1. Independence follows by scaling
   by a multiplicative generator and eliminating terms. Equality
   on a ternary basis determines an additive function, giving
   existence by a finite injection. Apply this argument twice to
   polar forms. See [separation](FormalResearch/Discrete/PackedNormSeparate.lean),
   [expansion](FormalResearch/Discrete/PackedNormExpand.lean) and
   [pair products](FormalResearch/Discrete/PackedNormPair.lean).
2. Subtract the constant from one symbol, obtaining q. Then
   q(x)+D(x,x) is additive, where D(x,y)=q(x+y)−q(x)−q(y).
   Hence the only remaining terms are products x^(3^i)x^(3^j).
   Along the cycle of 2s Frobenius exponents take the shorter
   gap d≤s. Each product is a conjugate of x^(3^d+1). For d<s
   the latter power already occurs in P since 3^d+1<3ℓ−1.
   For d=s it is exactly N(x). See [sums](FormalResearch/Discrete/PackedNormAggregate.lean),
   [rotation](FormalResearch/Discrete/PackedNormRotate.lean),
   [reduction](FormalResearch/Discrete/PackedNormReduce.lean),
   [prefix readings](FormalResearch/Discrete/PackedNormRead.lean),
   [lifts](FormalResearch/Discrete/PackedNormLift.lean) and
   [the affine representation](FormalResearch/Discrete/PackedNormPoint.lean).
3. For a distinct list passing P, the doubled-moment theorem makes
   ΣN(xᵢ) the negative of a nonzero square. **Every nonzero element
   of U occurs**, via zero and the scaled b-th roots of unity,
   b=3ℓ−1. Thus the values of B are forced everywhere, and it is
   enough to test these orbit lists. See [the fixed group](FormalResearch/Discrete/PackedNormFixed.lean),
   [realization](FormalResearch/Discrete/PackedNormRealize.lean),
   [the unique factor](FormalResearch/Discrete/PackedNormFactor.lean)
   and [injectivity](FormalResearch/Discrete/PackedNormTest.lean).

### Independent checks and the excluded small dimension

Run `python3 -B scripts/check_norm.py`. Across all 81 or 729
field elements, the ternary prefix-plus-constant span increases
from rank 13 to 15 or 55 to 58 respectively, whether adding the
norm, **all** quadratic monomials or both. Each nonzero aggregate
appears 10 or 28 times among the scales. Exactly 48 of 81 and
11,232 of 19,683 square matrices in the two dimensions are
injective. At s=1 the restriction is real: on F₃² the forms
x²+y² and x²+xy+2y² both work after the identity on all 84
distinct triples, yet disagree on 108 six-multisets.

Seventeen modules passed `lake build` (2,759 jobs), `lake env
lean FormalResearch/Audit.lean` (717 checks, one axiom-free and the
others within propext, Classical.choice and Quot.sound), proof-token
and import checks, and `lake env leanchecker --fresh FormalResearch`.
The finite enumerations are not premises. No priority claim.

## Which lengths allow arbitrary quadratic side checks?

Continuation of [the doubled-moment result](https://github.com/mingulov/formal-research/commit/b77ef9697e6acceccf31cecd721dc919a3980326).
Keep the powers through 3ℓ−2, skipping multiples of three, in the
field K of order 3^k. Append any t prime-field functions, not
necessarily readings of the missing or doubled power. Safety means
that **no list of 3ℓ distinct values** has zero sum in this complete
encoding. Degree ≤d means all (d+1)-fold additive differences vanish.

Put b=3ℓ−1. Assume b divides 3^k−1.

* Any safe quadratic checks require **2t≥k**. For odd ℓ the
  same is true even for cubics.
* If b divides **no** 3^j+1 for j≥0, **no number** of quadratic
  checks can be safe. Again this includes cubics for odd ℓ.
  In particular this rules out every such quadratic repair at
  ℓ=4 when 5 divides k and at ℓ=8 when 11 divides k. At ℓ=4
  the degree bound is sharp: k cubic symbols always suffice,
  by keeping X^11=X·X·X^9 in full.
* For j≥1, ℓ=(3^(j−1)+1)/2 and k=2s with s any positive
  multiple of j, the minimum for quadratics is **exactly s**.
  At the odd lengths in this family the minimum stays s for
  cubics. Here 2b=3^j+1, so the doubled power is quadratic by
  Frobenius. The **same** projection of the doubled power on K
  works for every ℓ≥1 (degree two is asserted only in the family).
* Separately, consider linear readings of X^b, which can have
  much higher degree. For odd ℓ, k=2s and b dividing some 3^j+1,
  the minimum is s, still assuming b divides 3^k−1. It is **not**
  necessary here that b divide 3^s+1 as in the previous sufficient
  condition for sharpness. For instance ℓ=5, s=6 has b=14, j=3.

See [side_quadratic and side_cubic](FormalResearch/Discrete/PackedTraceGrade.lean),
[trace_obstruction, trace_four and trace_eight](FormalResearch/Discrete/PackedTraceObstruction.lean),
[trace_four_sharp and trace_family](FormalResearch/Discrete/PackedTraceAttain.lean)
and [trace_orbit, twice_common](FormalResearch/Discrete/PackedTraceLinear.lean).
No converse to the general nonexistence test, no sharp minimum
width for arbitrary cubics at ℓ=4 or ℓ=8, and no bound on all
trigger laws or on the hypergraph exponent from these obstructions.

### Why more symbols need not help

Fix u of order b. For a scalar f let

    q(z) = f(0) + Σ_{i=0}^{b−1} f(z u^i).

At z≠0 this list passes the old prefix and has distinct entries.
The sum q is invariant under multiplication by u, has q(0)=0 and
does not increase the degree. If b is even, invariance under −1
drops a cubic bound to two. A safe t-tuple has no common nonzero
zero of these sums; Chevalley–Warning gives k≤2t. For readings
σ(X^b), safety implies σ(z^b)≠0 at z≠0, hence also
σ(z^(3^j+1))≠0 if b divides 3^j+1. Apply the same quadratic
bound to this last system. See [the orbit sums](FormalResearch/Discrete/PackedTraceOrbit.lean).

For the stronger impossibility, polarize the quadratic q to
B(x,y)=q(x+y)−q(x)−q(y). This is biadditive and

    B(ux,y) = B(x,u⁻¹y).

Thus B(P(u)x,y)=B(x,P(u⁻¹)y) for every polynomial P with
prime-field coefficients. Take P(X)=∏_{i<k}(X−u^(3^i)).
Its coefficients are fixed by Frobenius, P(u)=0, and P(u⁻¹)≠0
exactly when the inverse is not a Frobenius conjugate. So B
vanishes identically. Now q is additive and q((u−1)x)=0, hence
q=0 identically. The same distinct list defeats all the symbols.
See [the separating polynomial](FormalResearch/Discrete/PackedTraceFrobenius.lean),
[polarization](FormalResearch/Discrete/PackedTracePolar.lean) and
[adjoint transfer](FormalResearch/Discrete/PackedTraceAdjoint.lean).

### Verification

Run `python3 -B scripts/check_trace.py`: all 21 and 78 monomials
through degree two vanish on the two basic bad orbits and their
15 and 66 spanning scale tests. Over F₈₁ and F₇₂₉, respectively,
all 80 and 728 nonzero scales of the positive examples give
nonzero fixed-field moments; the monomial reading tables have
ranks 2 and 3. Of 768 family parameter tests, 192 odd-length
cases miss the old divisibility condition. Eight Lean modules:
`lake build` (2,742 jobs), `lake env lean FormalResearch/Audit.lean`
(665 checks, one axiom-free, others within propext, Classical.choice
and Quot.sound), the proof-token scan, `python3 scripts/check_imports.py`
and `lake env leanchecker --fresh FormalResearch` passed. No priority claim.

## A parity-free lower bound from a doubled moment

Continuation of [the earlier parity-restricted results](https://github.com/mingulov/formal-research/commit/e6a14d487bc1048e67c94f502d9f8e64e7fda68f).
For the same supremum over finite simple hosts, r≥3 and **every** ℓ≥2,

    s(C_{rℓ}^(r)) − rℓ ≥ (r−2)/(8ℓ−2).

This fills the previously missing class ℓ≡0 mod 4. In particular the
bounds at ℓ=4 and ℓ=8 are (r−2)/30 and (r−2)/62, both stronger than
the earlier length-independent clock bound. Use the stronger existing
(r−2)/(4ℓ−2) for ℓ≡2 mod 4 and take the maximum with the clock bound
for long lengths. No assertion of optimality, finite attainment of
the endpoint, or asymptotic improvement at fixed r and growing ℓ.
See [twice_moment_witness, twice_moment_excess, quadrupled_rank and
octupled_rank](FormalResearch/Discrete/PackedTwiceExcess.lean).

### Why doubling works even when the common slope is a nonsquare

Let n=3ℓ, b=n−1. For n **distinct** field values xᵢ in characteristic
three write pⱼ=Σxᵢʲ. Suppose p₀,…,p_{n−2} vanish. Then

    p_{2b} = −p_b² ≠ 0.

Indeed P(X)=∏(X−xᵢ) has derivative p_b: its derivative agrees with
the common slope at all n points and has smaller degree. Consequently
only powers divisible by three and the linear term p_b X occur in P.
See [rootBook_derivative and rootBook_sparse](FormalResearch/Discrete/PackedTwicePolynomial.lean).
The resulting recurrence shows pⱼ=0 when j≡1 mod 3 and **j<2b**.
For j≥n, the linear term uses index j−n+1<n−1 and each other term
uses a smaller index of the same residue class. At j=2b the linear
term instead contributes p_b². The strict cutoff matters.
See [tally_one and tally_twice](FormalResearch/Discrete/PackedTwiceRecurrence.lean).

Keep the original full powers through n−2 with multiples of three
omitted as before, then append the half-field projection of X^(2b)
**in place of** the projection of X^b. If a distinct list returns,
linearity puts a nonzero square in the kernel, impossible. A returning
list with a repetition already has at most ℓ distinct entries by the
existing interpolation argument. See [twice_return and twice_count](FormalResearch/Discrete/PackedTwiceCount.lean).
Over a field of order 3^(2s) this costs s(4ℓ−1) ternary entries;
[twice_curve_bound](FormalResearch/Discrete/PackedTwiceField.lean)
gives normalized return probability at most ℓ^(3ℓ)/3^s. The existing
role and finite-host construction then proves the claimed exponent.

### Negative controls and verification

The old X^b projection really can fail at the new lengths. For
(ℓ,s)=(4,5),(8,11), take the b-th roots of unity in F_{3^s}, scale
by z=1+i with i²=−1 in the quadratic extension and adjoin zero.
Then τ=z^b is nonsquare; the quotient by τ F_{3^s} annihilates the
old last moment −τ but detects −τ². This is a failure of those valid
half-field kernels, not an impossibility theorem for every encoding.

Run `python3 -B scripts/check_twice.py`: 39,365 feasible multiplicity
patterns/lengths over F₉, 19,674 independent Newton-sum tests for
distinct splitting-field lists and the two explicit negative controls
above. On the pinned Lean 4.33.0 and Mathlib, `lake build` (2,734
jobs), `lake env lean FormalResearch/Audit.lean` (624 named checks:
one axiom-free, others within propext, Classical.choice and Quot.sound),
`python3 scripts/check_imports.py`, the proof-token scan, and
`lake env leanchecker --fresh FormalResearch` passed. No numerical
check is a premise and no priority claim is made.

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
