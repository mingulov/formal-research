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
| Binary information combining | #18, ERASURE.md | Not started |
| Qubit capacity horizon | #18, QUANTUM_HORIZON.md | Not started |
| Fisher information and secret key | #18, FISHER_KEY.md | Not started |
| Secret key at rank ≤4 | #18, RANK_FOUR.md | Not started |

Initial lemma: FormalResearch.Discrete.positive_left_of_shortest_split captures only the local positive-score argument in linear.md (#15), not the full cut certificate, algorithm or complexity claim.

For each future proof record the original commit, exact declaration and statement mapping, missing lemmas, check results, and remaining gaps. Status: not started / counterexample / conditional / lemma checked / theorem checked / independently reviewed.

## Six-returns over F₈₁: cubic spectrum, quartic minimum and equality

**Theorems checked by isolated kernel replay.** This extension builds on
the [field bridge](https://github.com/mingulov/formal-research/pull/17)
at 359cec11a47141e734ae80ac045671614bee597d. In the constructed field
K of order 81, a return is a set of six **distinct** elements satisfying

    Σ x = Σ x² = Σ x⁴ = 0.

A scalar check f : K → F₃ misses a return when its six outputs also sum
to zero. There are exactly **1,296 unordered returns**.

| Additive degree at most | Minimum number missed | Fraction |
|---:|---:|---:|
| 2 | 324 | 1/4 |
| 3 | 81 | 1/16 |
| 4 | 81 | 1/16 |

All three minima are attained. Raising the degree from three to four
adds **no minimizers**. For checks of **exactly** additive degree four,
the sharp minimum is **234/1,296 = 13/72**. The degree-four condition
means all fifth additive differences vanish and some fourth difference
does not. The proof gives the lower bound for every such function and
an explicit attaining polynomial. The [equality theorem](#equality-in-exact-degree-four)
classifies all minimizers in this exact-degree class.

Each minimizing cubic misses the 81 translates of a single block.
For each of the 16 exceptional labels there are exactly two optimal
response vectors, negatives of each other. Thus two scalar minimizers
either agree up to sign on return sums or detect every return jointly.

Here `FiveDegree.AdditiveDegree d f` means that every (d+1)-fold
iterated difference vanishes at every center in arbitrary directions.
The original `FiveBlocks.Degree b f` means a polynomial of total degree
≤3 (true) or ≤2 (false) on four free ternary coordinates. Generators
multiply three entries chosen with repetitions from x₀,…,x₄,1, with
x₄=−x₀−x₁−x₂−x₃. For degree ≤2 the third factor must be 1. Close
under addition, scaling and pointwise equality. At both degrees the
two definitions are proved equivalent.

The table counts **distinct vectors of return sums**, not functions or
polynomials. These are all possibilities in degree ≤3. Only 324 and
1296 occur in degree ≤2. We give no quartic histogram or unrestricted
optimum. All results use this concrete field and fixed prefix
(x,x²,x⁴). There is no claim of priority.

| Missed returns | Cubic response vectors |
|---:|---:|
| 81 | 32 |
| 324 | 52,200 |
| 405 | 69,120 |
| 432 | 4,548,960 |
| 486 | 103,680 |
| 567 | 320 |
| 648 | 8,640 |
| 810 | 16 |
| 1,296 | 1 |
| **Total** | **4,782,969** |

### Source and main declarations

All names below are under `FormalResearch.Discrete`.

* [FiveCycle.exact_totals](https://github.com/mingulov/formal-research/blob/a48445d0c54cebcfc903276b99501294d2b6c840/FormalResearch/Discrete/FiveCycle.lean)
  proves the original cyclic result.
* [FiveBlocks.exact_field_returns](https://github.com/mingulov/formal-research/blob/0a0f0e8c8bc0ecbaa54c8493fefe2f1fee1308c7/FormalResearch/Discrete/FiveBlocks.lean)
  transfers the model to every unordered field return.
* [FiveDegree.degree_iff](https://github.com/mingulov/formal-research/blob/79002924bee46c11a1db20dd453ccdde86788061/FormalResearch/Discrete/FiveDegree.lean)
  and `exact_additive` justify the additive-degree formulation.
* [FiveSpectrum.exact_spectra](https://github.com/mingulov/formal-research/blob/79002924bee46c11a1db20dd453ccdde86788061/FormalResearch/Discrete/FiveSpectrum.lean)
  gives both exact supports, including sparse witnesses.
* [FiveExtremes.catalog_exact](https://github.com/mingulov/formal-research/blob/79002924bee46c11a1db20dd453ccdde86788061/FormalResearch/Discrete/FiveExtremes.lean),
  `missed_class`, `opposite`, `two_optimal` and `perfect_pair` classify
  the optimal responses and joint misses.
* [FiveHistogram.exact_histogram](https://github.com/mingulov/formal-research/blob/79002924bee46c11a1db20dd453ccdde86788061/FormalResearch/Discrete/FiveHistogram.lean)
  gives a list with no duplicate vectors, an equivalence for membership
  and the count at every natural argument (zero off the table).
* [FiveQuartic.exact_quartic](https://github.com/mingulov/formal-research/blob/c1c799db49e2e768af6af62daf4101cef0f905c8/FormalResearch/Discrete/FiveQuartic.lean)
  proves the quartic minimum, unchanged equality class and lower
  bound for exact degree four.
* [FiveWitness.exact_degree_example](https://github.com/mingulov/formal-research/blob/6555e289c74ef8197dad30906db272478b17d575/FormalResearch/Discrete/FiveWitness.lean)
  gives the attaining example with 234 misses outside the cubic class.
* [FiveExact.exact_quartic_minimum](https://github.com/mingulov/formal-research/blob/d67c8e94781970610f26746887cc8cce42463fbc/FormalResearch/Discrete/FiveExact.lean#L278)
  closes the earlier interval [108,234] from [#18](https://github.com/mingulov/formal-research/pull/18)
  at abbae60b1c6d8b928b4c16b0e9fe7619ce2fffb4. Source of the new
  self-contained argument: d67c8e94781970610f26746887cc8cce42463fbc.
  It uses the same complete, permutation-free enumeration and the same
  additive-degree and zero-count definitions as the earlier bounds.

### Proof map

* [FiveField](https://github.com/mingulov/formal-research/blob/0a0f0e8c8bc0ecbaa54c8493fefe2f1fee1308c7/FormalResearch/Discrete/FiveField.lean)
  constructs the field by cyclic convolution on the sum-zero subspace of
  F₃⁵. `fieldStructure` supplies all the field laws. Cubing permutes the
  coordinates, `order` proves x⁸¹=x and `orbit` identifies the solutions
  of x⁵=u⁵ for u≠0 with the five rotations of u.
* [FiveReturns](https://github.com/mingulov/formal-research/blob/0a0f0e8c8bc0ecbaa54c8493fefe2f1fee1308c7/FormalResearch/Discrete/FiveReturns.lean)
  classifies all returns without assuming a global count. Newton's
  identities and translation give a centered equation t⁶=B t−C with
  B≠0. Its power sums satisfy p₅=−B, p₇=p₈=p₁₃=0 and p₁₀=−B².
  Then p₂₈=B³p₁₃−C³p₁₀=C³B², yet p₂₈³=p₄=0 by t⁸¹=t. Thus C=0.
  The root polynomial is (T−v)⁶−u⁵(T−v), with unique (v,u⁵).
* `FiveBlocks.bijection` proves the converse and identifies unordered
  returns with 81 centers times 16 nonzero rotation orbits. `length`,
  `distinct` and `complete` verify the enumeration up to `List.Perm`.
  `output_perm` shows the sum is well-defined; `count_eq` proves that
  counting zero-sum entries in this enumeration gives exactly the
  cyclic loss. No label multiplicity is assumed.
* `FiveCycle.exact_prices` proves the bounds one and four at **every**
  center simultaneously using translation closure and a structured
  table valid for all polynomial coefficients. The witnesses are
  Σᵢ xᵢ²(1+xᵢ₋₁+xᵢ₊₁) and Σᵢ xᵢ², with cyclic indices.
  `FiveCycle.exact_totals` sums these bounds.
* For the converse degree implication, take successive coordinate
  steps using g(x+t u)=g(x)+t Δᵤg(x)+(t−t²) Δᵤ²g(x) over F₃.
* For a cubic, the response for each label is affine in the center.
  The slopes in any direction are controlled by one ternary pair. A
  nonzero pair changes twelve columns, forcing at least 324 misses.
  Two independent slope pairs force exactly 432. This is the
  translation split in [FiveGap](https://github.com/mingulov/formal-research/blob/79002924bee46c11a1db20dd453ccdde86788061/FormalResearch/Discrete/FiveGap.lean).
* `FiveExtremes.synth_ok` realizes all 14 scalar parameters by
  sparse polynomials. `code_returns` says these parameters determine,
  and are determined by, all return sums. For each centered word,
  6,240 slope assignments have rank two. The remaining assignments
  have image in one of four lines, with 3⁴ choices per line including
  zero. A four-line incidence identity and tables of nine entries
  per axis give the histogram without evaluating millions of vectors.
* [FivePlane](https://github.com/mingulov/formal-research/blob/c1c799db49e2e768af6af62daf4101cef0f905c8/FormalResearch/Discrete/FivePlane.lean)
  evaluates all columns on a common 3 by 3 grid. A binary quadratic
  with Hessian determinant δ has at least 0, 1 or 2 zeros according
  to the representative of δ. The four projective determinants force
  at least 108 misses unless all second responses vanish or factor
  jointly as p·d(u)d(v) for a nonzero pair p and functional d.
* [FiveQuarticSpan](https://github.com/mingulov/formal-research/blob/c1c799db49e2e768af6af62daf4101cef0f905c8/FormalResearch/Discrete/FiveQuarticSpan.lean)
  reduces linear identities to cubics and 19 monomials. Twenty
  second-response entries and four odd first differences recover
  the degree-four part. Two linear equations on the first twenty
  entries exclude every nonzero common square. All matrix entries,
  the left inverse and the two equations are checked in the kernel.
  In the remaining low-loss case, the response is constant across
  centers and the recovered quartic part is zero.

* For the upper bound, in sum-zero cyclic coordinates (a,b,c,d,e),
  evaluate
  `c²d² − ac²d − acd² − ce + abc + cde + a²e + abe + b²c`.
  `FiveWitness.affine_step` bounds the degree of this polynomial. A
  packed table is proved equal to its values at all 81 points before
  summing the losses. The cubic gap excludes degree at most three.

### From the quartic interval to the exact minimum

The key reduction applies only to a **strict** improvement on 234.
It does not assume periodicity, and it gives no claim that every
minimizer is periodic.

1. At each of 16 labels the response is quadratic in the center.
   `FivePolar` counts equal-value pairs via the radical.
   `FiveIntersection` bounds the sizes and intersections of the
   radicals of the four projective combinations of two forms.
   Nonzero motion on the radical forces a balanced column.
   `FiveNarrow` reduces a hypothetical aperiodic improvement to two
   rank-one forms on an axis whose odd slopes vanish. The verified
   interpolation in `FiveFlat` and seven dual tests in `FivePencil`
   exclude this case. Consequently `FivePencil.period_below` gives
   a common nonzero translation period of all **responses**, not
   necessarily of the function.
2. `FiveNormalize` transports this period to the first coordinate,
   preserving degree and loss. Seven ternary entries of the 24 probes
   determine the leading part modulo cubics; negation reduces the
   nonzero cases to 1,093 codes. `FiveScreen.twenty_five` leaves only
   25 possible codes using plane determinants and motion on radicals.
   The lower terms are still unrestricted.
3. On the quotient each of the 27 centers has three identical lifts.
   `FiveExact.representation` proves that one pair of gradient triples
   and one six-trit constant word work simultaneously for all labels.
   It checks eight interpolation rows on 19 quartic monomials and
   extends them by quartic induction. It is sufficient to cover the
   actual checks; there is no assumption that every tuple occurs.
4. `FiveSignal` proves pointwise ternary arithmetic, binary summation
   and comparison on bit masks. `FiveLedger.ledger` covers 25 × 729
   gradient lanes and 729 constant words per lane. Two even constants
   are shared between the axes; only the two odd constants per axis
   are minimized independently. The kernel checks the packed inequality:
   every quotient cost is at least 78. Thus every putative improvement
   misses at least 3 × 78 = 234 returns, a contradiction. Combining this
   with `FiveWitness` proves the minimum. No native evaluation, external
   search or unverified enumeration is a premise.

### Equality in exact degree four

The formal statement is [FiveAffine.classification](https://github.com/mingulov/formal-research/blob/bb7a2cb939551d7679553b6ec0a4b0c61721f71f/FormalResearch/Discrete/FiveAffine.lean#L343),
source commit `bb7a2cb939551d7679553b6ec0a4b0c61721f71f`. It builds on the
[sharp minimum in #19](https://github.com/mingulov/formal-research/pull/19)
at fbf13e5e6b3740b07ebd790afba6d4fc2b46bab7
([successful checks](https://github.com/mingulov/formal-research/actions/runs/49906714003)).

Let F be the explicit polynomial in `FiveWitness.witness` displayed
above. For an **arbitrary** f : K → F₃ the following are equivalent:

* f has exact additive degree four and misses 234 returns;
* there are a ≠ 0 and w in K, a sign σ in {1,−1}, j in {0,1}, and
  g : K → F₃ of additive degree at most three summing to zero on
  **every** return, such that for all x in K

      f(x) = σ F(((x+w) a)^(3^j)) + g(x).

In the source, `reframe` applies translation, nonzero dilation and a
choice of output sign. `model` chooses F or its pullback by cubing
(`FiveField.cube`). `Invisible` includes both the degree condition and
the universal vanishing condition. These parameters need not be unique.
The result classifies checks up to adding such a g. In particular, it
neither asserts that f itself is periodic nor counts distinct supports.

1. The strict argument alone cannot handle equality. `FiveTangent`
   shows that an aperiodic optimum would have a normalized common
   radical vector and an axis with zero odd slopes and at most 36
   misses. `FiveShear` recovers the remaining three trits of the leading
   form by linear interpolation. Two plane tests show that a nonzero
   leading part then costs at least 72 on that axis. Hence all sixteen
   responses have a common nonzero period.
2. The weaker plane screen at equality admits 16 additional codes.
   `FiveAligned` checks the coupled constant minimization on both
   groups of gradient pairs. The 54 remaining lanes have code 92 or
   392, and each gradient pair is obtained by applying the two
   Hessians to a common vector. Translating by its negative kills
   both gradients, without changing the top probes. The remaining
   centered calculation leaves four explicit response arrays.
   `FiveOrbit.normal_form` proves the equivalence in the field model.
3. `FiveAffine.realized` obtains all four arrays from the witness. Its
   four packed function tables are verified pointwise before checking
   the probes, gradients and origin entries. The first-coordinate
   period follows from the mixed differences on a basis and first
   differences at the origin. Inverting the changes of frame gives
   `FiveAffine.response_orbit` for entire arrays, not only zero sets.
   Subtracting the appropriate model gives an invisible term: every
   return is accounted for up to permutation, and
   `FiveQuartic.static_is_cubic` bounds its degree. Conversely such a
   term preserves the loss, and the cubic gap excludes degree at
   most three for the resulting check.

### Reproduction

All 28 six-return modules use Lean 4.33.0 and only `Init` and one
another. The five classification modules were compiled from source
and replayed with a fresh kernel, including the final target
`FormalResearch.Discrete.FiveAffine`. The combined named audit checked
498 distinct declarations: 36 axiom-free, the rest using subsets of
`propext`, `Classical.choice` and `Quot.sound`. Of these, 64 are new
reports, one axiom-free. This isolated check is not a priority claim
or independent mathematical review. The draft's **Lean proof checks /
verify** workflow separately reports the repository-wide build, fresh
replay, axiom allowlist, named reports and import checks. The toolchain,
resolved manifest and workflow are unchanged.

From the repository root with the pinned Lean binaries on PATH:

```sh
set -eu
tmp=$(mktemp -d)
mkdir -p "$tmp/FormalResearch/Discrete"
modules='FiveCycle FiveField FiveReturns FiveBlocks FiveDegree FiveGap FiveSpectrum
FiveExtremes FiveHistogram FivePlane FiveQuarticSpan FiveQuartic FiveWitness
FivePolar FiveIntersection FiveNarrow FiveFlat FivePencil FiveNormalize
FiveSignal FiveScreen FiveLedger FiveExact
FiveTangent FiveShear FiveAligned FiveOrbit FiveAffine'
for m in $modules; do
  cp "FormalResearch/Discrete/$m.lean" "$tmp/FormalResearch/Discrete/"
  echo "import FormalResearch.Discrete.$m" >> "$tmp/Named.lean"
done
grep '^#print axioms FormalResearch[.]Discrete[.]Five' \
  FormalResearch/Audit.lean >> "$tmp/Named.lean"
(
  cd "$tmp"
  export LEAN_PATH="$PWD" LEAN_NUM_THREADS=1
  lean --version
  for m in $modules; do
    lean -j1 -o "FormalResearch/Discrete/$m.olean" "FormalResearch/Discrete/$m.lean"
  done
  lean -j1 Named.lean
  for m in FiveExtremes FiveHistogram FiveAffine; do
    leanchecker --fresh --verbose "FormalResearch.Discrete.$m"
  done
)
```

For the full repository checks from a clean checkout:

```sh
lake exe cache get
lake build
lake env leanchecker --fresh FormalResearch
lake env lean FormalResearch/Audit.lean
python3 scripts/check_imports.py
```
