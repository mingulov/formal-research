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

## Projective equivalence need not imply CCZ equivalence over F₇

**Theorem checked (isolated kernel replay).** Self-contained [source at the proof commit](https://github.com/mingulov/formal-research/blob/3a23399d9a5d5faf1b9e52d8864a46786c6f3d6a/FormalResearch/Discrete/SwapSeven.lean).

Over the prime field `Fin 7` with residue operations, define
B(x)=x⁵+x⁶−1 and A(x)=x²+x⁶−1. Both are −1 at zero.
Away from zero, B is inversion and A is squaring.

* `FormalResearch.Discrete.SwapSeven.witness` proves
  `ProjectiveEquivalent B A ∧ ¬ CCZEquivalent B A`.
  `separation` quantifies existentially over the pair.
* Projective equivalence uses the seven graph columns and vertical
  infinity. The determinant-one matrix with rows (0,−1,−1), (0,1,0),
  (1,1,2) sends the first ray set onto the second in both directions.
  `matrix_inverse` also checks its explicit inverse on all vectors.
* CCZ equivalence concerns the affine graphs alone and allows any
  bijective affine map, not just a restricted coordinate change.
  `noEmbedding` excludes even an injection preserving translations
  and graph membership in the forward direction. In B, translation by
  (2,5) preserves membership at (0,6), (2,4), (3,5). In A, no
  nonzero translation can do this at three distinct points.

This is a concrete instance of the question in Huczynska, Klawuhn
and Paterson, [Definition 2.14](https://arxiv.org/pdf/2510.04675v2#page=13)
and [§5, problem 4](https://arxiv.org/pdf/2510.04675v2#page=34).
Their [§2.1.1](https://arxiv.org/pdf/2510.04675v2#page=10) already
discusses the conic construction. No priority, minimality or result
over other fields is asserted.

### Verification and reproduction

The proof imports only `Init`. The checked source SHA-256 is
`9ccbc05e35fa68a9c84db9e1d525f25ffb2d6fabc56ef000c9502f8e4cd27d3e`. In an
isolated Lean 4.33.0 run the module compiled, all ten named dependency
reports were empty, and `leanchecker --fresh` replayed the module
successfully. These checks concern the module; see the current PR's
**Lean proof checks / verify** job for the repository-wide checks.
No independent statement review is asserted.

To repeat the isolated checks from the repository root with the
pinned Lean binaries on PATH, use a new directory:

```sh
set -eu
tmp=$(mktemp -d)
mkdir -p "$tmp/FormalResearch/Discrete"
cp FormalResearch/Discrete/SwapSeven.lean "$tmp/FormalResearch/Discrete/"
{
  echo 'import FormalResearch.Discrete.SwapSeven'
  grep '^#print axioms FormalResearch[.]Discrete[.]SwapSeven[.]' FormalResearch/Audit.lean
} > "$tmp/Named.lean"
(
  cd "$tmp"
  export LEAN_PATH="$PWD" LEAN_NUM_THREADS=1
  lean --version
  lean -j1 -o FormalResearch/Discrete/SwapSeven.olean FormalResearch/Discrete/SwapSeven.lean
  lean -j1 Named.lean
  leanchecker --fresh --verbose FormalResearch.Discrete.SwapSeven
)
```

The repository keeps its pinned Mathlib dependency and its normal
checks. From a clean checkout run:

```sh
lake exe cache get
lake build
lake env leanchecker --fresh FormalResearch
lake env lean FormalResearch/Audit.lean
python3 scripts/check_imports.py
```
