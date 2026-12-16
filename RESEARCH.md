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

## Exact cubic and quadratic losses on all six-returns over F₈₁

**Theorem checked (isolated kernel replay).** The final statement is
[`FormalResearch.Discrete.FiveBlocks.exact_field_returns`](https://github.com/mingulov/formal-research/blob/0a0f0e8c8bc0ecbaa54c8493fefe2f1fee1308c7/FormalResearch/Discrete/FiveBlocks.lean).
The [original cyclic-model proof](https://github.com/mingulov/formal-research/blob/a48445d0c54cebcfc903276b99501294d2b6c840/FormalResearch/Discrete/FiveCycle.lean)
is unchanged.

### Statement

Take six **distinct** elements of the field K of order 81 satisfying

    Σ x = Σ x² = Σ x⁴ = 0.

Two orderings of the same six elements are identified. One ternary
check f : K → F₃ misses a set when its six outputs also sum to zero.
There are exactly **1,296** such unordered returns. The sharp miss counts
are **81** for checks of coordinate degree at most three and **324** for
degree at most two. A cubic check can therefore reduce the minimum
missed fraction from 1/4 to 1/16. Both minima are attained.

The exact class `FiveBlocks.Degree b f` uses `FiveCycle.Poly b` on
four free ternary coordinates. Append x₄ = −x₀−x₁−x₂−x₃. The generators
multiply three entries from x₀,…,x₄,1, with repetitions; for `b=false`
the third factor must be 1. Close under addition, scalar multiplication
and pointwise equality. The extra coordinate is linear, so this is the
span of all monomials of total degree ≤3 or ≤2. The statement uses
coordinate polynomials, not a hypothesis about vanishing iterated
differences. It is about the fixed prefix (x,x²,x⁴), a single ternary
output and this concrete field. No claim for unrestricted functions,
other output widths, larger fields or priority is intended.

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

### Reproduction

An isolated rebuild of the four sources with Lean 4.33.0 and only
`Init` passed, followed by fresh kernel replay of all four modules.
The 61 named dependency reports for this result used only `propext`,
`Classical.choice` and `Quot.sound` or had no axiom dependencies.
This is a local recheck, not an independent mathematical review.
See the current draft's **Lean proof checks / verify** run for the
project-wide build and audit. The toolchain, resolved manifest and
verification workflow are unchanged.

From the repository root with the pinned Lean binaries on PATH:

```sh
set -eu
tmp=$(mktemp -d)
mkdir -p "$tmp/FormalResearch/Discrete"
for m in FiveCycle FiveField FiveReturns FiveBlocks; do
  cp "FormalResearch/Discrete/$m.lean" "$tmp/FormalResearch/Discrete/"
  echo "import FormalResearch.Discrete.$m" >> "$tmp/Named.lean"
done
grep -E '^#print axioms FormalResearch[.]Discrete[.]Five(Cycle|Field|Returns|Blocks)[.]' \
  FormalResearch/Audit.lean >> "$tmp/Named.lean"
(
  cd "$tmp"
  export LEAN_PATH="$PWD" LEAN_NUM_THREADS=1
  lean --version
  for m in FiveCycle FiveField FiveReturns FiveBlocks; do
    lean -j1 -o "FormalResearch/Discrete/$m.olean" "FormalResearch/Discrete/$m.lean"
  done
  lean -j1 Named.lean
  for m in FiveCycle FiveField FiveReturns FiveBlocks; do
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
