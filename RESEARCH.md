# Research index

Original private notebooks: [impwaf](https://github.com/mingulov/impwaf). All claims are candidates. No full theorem is verified at bootstrap.

| Candidate | Source | Status |
|---|---|---|
| Chronological prefix sharing, pointwise predecessor dominance | [#12](https://github.com/mingulov/impwaf/pull/12) | Theorem checked (pointwise, including endpoint wishes) |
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

## #12 · Chronological prefix sharing

Source: [fixed-order theorem and proof](https://github.com/mingulov/impwaf/blob/2c0af6cb0ee4c8ea8221c3b7127a1dcd38ee1123/research/2026-12-13-night-discovery/README.md#L215-L225) at `2c0af6cb0ee4c8ea8221c3b7127a1dcd38ee1123`, linked from [the #12 notebook](https://github.com/mingulov/impwaf/blob/b2f1c24c1982449655edb5d8141de30e23450ef2/research/2026-12-13-night-discovery/README.md#L131). [Earlier detailed version](https://github.com/mingulov/impwaf/blob/f31aa1d20b6817b207c209af5f8dd12765c9d310/research/2026-12-13-night-discovery/README.md#L7-L11) distinguishes the expected-linear implementation from the mathematical conversion.

**Theorem checked:** [`FormalResearch.Discrete.Chronology.pointwise_predecessor_dominance`](FormalResearch/Discrete/Predecessor.lean). One new layout, not one per step, simultaneously matches or beats every raw full-history prefix credit. The theorem quantifies over all item types, all finite fixed chronologies (rows 0 through `last`), all original layouts and all nonnegative real weights. Positive weights are a special case. Rows may be empty; identity is atomic and each row is duplicate-free, i.e. a freely ordered item set. Row contents are preserved by literal list permutations.

- `Problem` requires each item's support to be an interval. Optional protected last positions must already hold in the given layout and be first or final uses of the item. Take `wish := fun _ _ => False` for the unconstrained version.
- `historical_history` witnesses the longest old prefix, and `mass_le_history` proves that item count selects a maximum raw weight even at zero-weight ties. The final statement also compares to every explicit old witness and prefix, avoiding reliance on an assumed optimum.
- `Historical.trace` composes prefix witnesses, `Problem.compatible` protects terminal positions, and `Hit.promote_both` proves stable common promotion cannot decrease weighted hits. `Problem.realize` proves the more general simultaneous threshold conversion by splitting at a weakest edge.
- **Negative results checked:** `interior_terminal_obstruction` proves [0] / [1,0] / [0] fails if 0 must stay last in the middle; `gap_obstruction` proves [0] / [] / [0] fails without contiguous lifetimes. Independent exact enumeration of 1–4 rows over three weighted items (1,3,7) matched all 23,500 chronological layouts and 8,712 strict old-history advantages, preserving every eligible endpoint terminal at once.
- **Scope:** this is the full pointwise existence theorem, not a proof of the separate expected-linear algorithm under hashing, online reuse, token-level partial files, or deployed performance. The recursive proof uses finite maxima and existential choices, not a time-certified implementation.

Validation: all nine manifest revisions checked; Lean 4.33.0, Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`. `lake build`: success, 849 jobs. Named audit: all 23 declarations use only [propext, Classical.choice, Quot.sound]. Fresh kernel replay exited 0; all proof modules imported. The starter proof only changes to narrower imports for bounded replay, not its statement or tactics.

```sh
lake exe cache get Mathlib.Data.Real.Basic Mathlib.Algebra.Order.Field.Basic Mathlib.Tactic.Linarith
lake build
lake env lean FormalResearch/Audit.lean
lake env leanchecker --fresh FormalResearch
python3 scripts/check_imports.py
```

Recovery: rerun the commands from this draft's head. For a separate implementation proof, use a minimum-Cartesian tree of the thresholds, then verify the node intersection/terminal rule and total-incidence bound; this proof does not depend on that algorithm.
