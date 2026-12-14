# Research index

Original private notebooks: [impwaf](https://github.com/mingulov/impwaf). All claims are candidates. No full theorem is verified at bootstrap.

| Candidate | Source | Status |
|---|---|---|
| Chronological prefix sharing, pointwise predecessor dominance | [#12](https://github.com/mingulov/impwaf/pull/12) | Not started |
| Robust charging minimax / nonmonotone labels | [#12](https://github.com/mingulov/impwaf/pull/12) | Not started |
| Moving-arc discrepancy | [#13](https://github.com/mingulov/impwaf/pull/13) | Not started |
| Metric tours on finite abelian groups | [#14](https://github.com/mingulov/impwaf/pull/14) | Not started |
| Linear offset maximum-segment index | [#15](https://github.com/mingulov/impwaf/pull/15) | Theorem checked: exact index and abstract linear work bound |
| Streaming MPHF construction | [#16](https://github.com/mingulov/impwaf/pull/16) | Not started |
| Ordinary vs composable pattern counting | [#17](https://github.com/mingulov/impwaf/pull/17) | Not started |
| Positive indecomposable tensor square | [#18](https://github.com/mingulov/impwaf/pull/18), QUBIT_QUTRIT.md | Not started |
| Binary information combining | #18, ERASURE.md | Not started |
| Qubit capacity horizon | #18, QUANTUM_HORIZON.md | Not started |
| Fisher information and secret key | #18, FISHER_KEY.md | Not started |
| Secret key at rank ≤4 | #18, RANK_FOUR.md | Not started |

Initial lemma: FormalResearch.Discrete.positive_left_of_shortest_split captures only the local positive-score argument in linear.md (#15), not the full cut certificate, algorithm or complexity claim.

For each future proof record the original commit, exact declaration and statement mapping, missing lemmas, check results, and remaining gaps. Status: not started / counterexample / conditional / lemma checked / theorem checked / independently reviewed.

## #15 · Offset maximum segments

Source: [linear.md, “The cut certificate”](https://github.com/mingulov/impwaf/blob/6c2c5b59be448265811705e9d711b3d5348b5333/research/2026-12-14-amber/linear.md#the-cut-certificate) at `6c2c5b59be448265811705e9d711b3d5348b5333`. Status: **theorem checked**. The first checkpoint below covers only the cut certificate. Later checkpoints extend it to the full whole-array index.

- `FormalResearch.Discrete.Offset.shortest_is_component`: for arbitrary real prefix values `P`, arbitrary real offset `α`, and every nonempty shortest maximizer in an input of length `n`, the interval equals an entire connected component of the path with edges retained precisely for `min(Lⱼ,Rⱼ) > α`. The hypotheses imply `n ≥ 1`; there is no distinctness, generic-position or positivity assumption. This is necessity only.
- Array positions in the source are 1-based. The segment `[a,b)` in Lean is `[a+1,b]` there. Set `P i` to the sum of the first `i` values: the score is `P b - P a - α*(b-a)`; arbitrary prefix values are allowed since subtracting a constant from all prefixes cancels. `Shortest` compares with **all** nonempty intervals first by score, then length, without breaking remaining ties.
- In the same namespace: `peak_gt_iff`, `mean_gt_iff`, and `weight_gt_iff` prove the finite maximum-mean cut test exactly; `score_split` handles adjusted sums. `component_iff` proves that open internal cuts and blocked external cuts are equivalent to equality with the whole set of vertices reachable from `a` (all intervening edges open).
- Negative controls: on `(0,0)` at zero the long maximizer is not a component; on `(4,-3,1)` at zero the last two elements form a non-optimal component. A separate exact rational search over lengths 1–6, alphabet `{-1,0,1}`, and all distinct weights plus offsets `{-2,0,2}` passed 5,423 cases; 2,360 fail if shortestness is dropped. This is not a substitute for the universal proof.
- Local validation: Lean 4.33.0 (`d8b18978322de05a8f3dba51ef03cf5461676c17`), Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`; all nine manifest revisions checked. `lake build`: success, 849 jobs. `lake env lean FormalResearch/Audit.lean`: seven results, each [propext, Classical.choice, Quot.sound]. `lake env leanchecker --fresh FormalResearch`: exit 0, silent. `python3 scripts/check_imports.py`: all proof modules imported.
- Recovery: from the draft head, run the following. The targeted imports avoid replaying all of Mathlib without changing any proof or checker policy. The same commands apply to the later checkpoints.

```sh
lake exe cache get Mathlib.Data.Real.Basic Mathlib.Algebra.Order.Field.Basic Mathlib.Tactic.Linarith
lake build
lake env lean FormalResearch/Audit.lean
lake env leanchecker --fresh FormalResearch
python3 scripts/check_imports.py
```

### Cartesian candidates and weight scans

Same source, “Two linear scans give the cut values” and “One Cartesian tree gives the candidates”. All names below are in `FormalResearch.Discrete.Offset`.

- `Cartesian.component_mem` covers arbitrary tied weights and any valid recursively minimum-split tree. Crucially, a subtree lies within the global input, so cuts at its internal boundaries really are input cuts. `Cartesian.size`, `Cartesian.nodup` and `Cartesian.bounds` establish exactly 2n−1 distinct legal node intervals.
- `all_offsets_candidates` proves that one explicit monotone stack works at **all** real offsets; it keeps the earlier cut on equality. Frames retain already-completed left subtrees. Popping uses both the old ancestor bound and the new cut bound: the latter alone does not justify a heap for the popped subtree. `scan_correct` counts exactly 2(n−1) pushes, pops and final frame closures. `Tree.visit_eq` justifies the accumulator traversal rather than repeated concatenation.
- Negative check: independently compared recursive and stack construction, including both tie directions, for all 1–8 vertex paths with weights in `{-1,0,1}` and four thresholds (26,240 cases). No candidate or component mismatch.
- Validation checkpoint: `lake build` passed (850 jobs); the named audit printed 18 declarations, all restricted to the three permitted axioms. Fresh kernel replay and import check both passed. The density scans are addressed below.
- `density_correct` proves that every incoming hull edge has the globally maximum mean at its endpoint. `pop_safe` and `stop_safe` justify removing a non-increasing slope, including equality, and terminating on a strictly increasing one. `reversed_left` handles reversal by negating reflected prefix values, without rebuilding sums. `cutArray_correct` proves all n−1 indexed thresholds, not merely a sufficient approximation.
- `linear_candidates` composes those passes with Cartesian construction: all 2n−1 legal distinct candidates for all real offsets, with at most 6(n−1) stack steps counting all pushes, pops and final Cartesian closures. Reversing, zipping and packing the weight array are separate linear traversals. The source's exact-real arithmetic and indexed prefix/weight reads are the cost model, not machine floating point or bit complexity.
- Independent end-to-end negative search: 1,092 ternary inputs of lengths 1–6, every pairwise intersection plus offsets −10, 0, 10 and all neighboring midpoints, 32,244 comparisons against direct enumeration with the earliest-start tie-break. No counterexample. This test extends beyond the part proved at this checkpoint.
- Validation checkpoint: `lake build` passed (851 jobs); all 33 named declarations use only allowed axioms. Fresh kernel replay and import check both passed. The commands above remain valid. Length buckets and logarithmic queries follow.

### End-to-end theorem

Source: [linear.md, claim and “Linear ordered output”](https://github.com/mingulov/impwaf/blob/6c2c5b59be448265811705e9d711b3d5348b5333/research/2026-12-14-amber/linear.md#linear-ordered-output), same immutable SHA. In Lean, start with **`FormalResearch.Discrete.Offset.all_offsets_index`** in [OffsetIndex.lean](FormalResearch/Discrete/OffsetIndex.lean), then inspect `Answer`, `preprocess`, `Index.query`, and `work`.

For **any** input `x : ℕ → ℝ` (only the first `n` entries matter) and **any** `0 < n`, preprocessing takes no supplied witnesses. It builds prefix sums, both maximum-mean scans, an indexed threshold table, a Cartesian stack, length buckets, the ordered envelope and a packed index. Every real query returns a legal interval whose **literal sum of shifted input entries** is greatest over all nonempty intervals, then of least length, then of earliest start. The finite changes run from greatest threshold to least, without repeated thresholds or tie-only entries. Each listed interval first wins at its own threshold; the breakpoint set is exact.

- `lines_correct`: indexed bucket updates retain a globally winning representative at every real offset. They are in strictly decreasing length order. `exists_leader` enumerates intervals only inside a proof; the algorithm does not call it.
- `Well.addLine_correct`: one stack update agrees with pointwise comparison to the whole old envelope, not just its top. `all_offsets_envelope` proves simultaneous correctness and the amortized cost. The adjacent crossing uses the positive difference of integer lengths. At equality the shorter line wins.
- `Well.genuine`, `Well.exact_changes`: every activation is real and all are reported. `bisect_correct` and `Well.query_eq` justify binary search, including equality, the initial line and the empty-breakpoint singleton case.
- `value_adjusted` derives the score from raw input sums. `Leader.answer` transfers all three comparison clauses. `work_linear` proves ≤25n abstract pass/stack steps. `query_budget` bounds the actual binary search fuel by `Nat.log2 n + 2`. The output has at most 2n−1 entries including the initial interval.
- **Cost scope:** as in the source, exact real arithmetic/comparison, one-owner bucket writes and indexed reads are unit operations. `work` names the counted passes and stack counters. This is not a bound of 25n individual machine instructions. The linear storage argument follows from bounded cells per step and the output bound; no separate allocator/byte model is formalized. No floating-point stability, priority, subrange-index or runtime benchmark claim.
- **Checks:** first checkpoint `115fe36d3dd24510e1d964b94b551f073590a1f5` also passed [remote CI](https://github.com/mingulov/formal-research/actions/runs/49380517562), including a transitive allowlist audit of 74 declarations. The density checkpoint is `183e4cd8dc14e5f99d797a0070cd272b3ff47c97`. The bucket and envelope checkpoints passed fresh replay separately. Final local `lake build`: success, 855 jobs. Named audit: 70 declarations, all restricted to [propext, Classical.choice, Quot.sound]. Fresh kernel replay and import check both passed. The commands above reproduce the complete result.
