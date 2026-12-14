# Research index

Original private notebooks: [impwaf](https://github.com/mingulov/impwaf). All claims are candidates. No full theorem is verified at bootstrap.

| Candidate | Source | Status |
|---|---|---|
| Chronological prefix sharing, pointwise predecessor dominance | [#12](https://github.com/mingulov/impwaf/pull/12) | Not started |
| Robust charging minimax / nonmonotone labels | [#12](https://github.com/mingulov/impwaf/pull/12) | Not started |
| Moving-arc discrepancy | [#13](https://github.com/mingulov/impwaf/pull/13) | Not started |
| Metric tours on finite abelian groups | [#14](https://github.com/mingulov/impwaf/pull/14) | Not started |
| Linear offset maximum-segment index | [#15](https://github.com/mingulov/impwaf/pull/15) | Cut certificate theorem checked; algorithm pending |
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

Source: [linear.md, “The cut certificate”](https://github.com/mingulov/impwaf/blob/6c2c5b59be448265811705e9d711b3d5348b5333/research/2026-12-14-amber/linear.md#the-cut-certificate) at `6c2c5b59be448265811705e9d711b3d5348b5333`. Status: **theorem checked** for the complete cut certificate, not yet for the whole algorithm.

- `FormalResearch.Discrete.Offset.shortest_is_component`: for arbitrary real prefix values `P`, arbitrary real offset `α`, and every nonempty shortest maximizer in an input of length `n`, the interval equals an entire connected component of the path with edges retained precisely for `min(Lⱼ,Rⱼ) > α`. The hypotheses imply `n ≥ 1`; there is no distinctness, generic-position or positivity assumption. This is necessity only.
- Array positions in the source are 1-based. The segment `[a,b)` in Lean is `[a+1,b]` there. Set `P i` to the sum of the first `i` values: the score is `P b - P a - α*(b-a)`; arbitrary prefix values are allowed since subtracting a constant from all prefixes cancels. `Shortest` compares with **all** nonempty intervals first by score, then length, without breaking remaining ties.
- In the same namespace: `peak_gt_iff`, `mean_gt_iff`, and `weight_gt_iff` prove the finite maximum-mean cut test exactly; `score_split` handles adjusted sums. `component_iff` proves that open internal cuts and blocked external cuts are equivalent to equality with the whole set of vertices reachable from `a` (all intervening edges open).
- Negative controls: on `(0,0)` at zero the long maximizer is not a component; on `(4,-3,1)` at zero the last two elements form a non-optimal component. A separate exact rational search over lengths 1–6, alphabet `{-1,0,1}`, and all distinct weights plus offsets `{-2,0,2}` passed 5,423 cases; 2,360 fail if shortestness is dropped. This is not a substitute for the universal proof.
- Local validation: Lean 4.33.0 (`d8b18978322de05a8f3dba51ef03cf5461676c17`), Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`; all nine manifest revisions checked. `lake build`: success, 849 jobs. `lake env lean FormalResearch/Audit.lean`: seven results, each [propext, Classical.choice, Quot.sound]. `lake env leanchecker --fresh FormalResearch`: exit 0, silent. `python3 scripts/check_imports.py`: all proof modules imported.
- Recovery: from the draft head, run the following. The targeted imports avoid replaying all of Mathlib without changing any proof or checker policy. Next: prove the simultaneous Cartesian candidate theorem, then verify the scans, envelope and complexity separately.

```sh
lake exe cache get Mathlib.Data.Real.Basic Mathlib.Algebra.Order.Field.Basic Mathlib.Tactic.Linarith
lake build
lake env lean FormalResearch/Audit.lean
lake env leanchecker --fresh FormalResearch
python3 scripts/check_imports.py
```
