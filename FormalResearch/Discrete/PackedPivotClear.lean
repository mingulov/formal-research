import FormalResearch.Discrete.PackedPivotStep

/-!
# Eleven pivots contradict the constant character
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

set_option maxRecDepth 2048
variable {K : Type} [Field K] [CharP K 3] {c : ℕ → K}

def pivotRemoved := [40,58,60,70,67,76,69,79,75,78,80]

/-- Eleven small coefficient witnesses. Each final argument checks a
single row of eighty possible exponents by ordinary kernel reduction. -/
theorem pivot_clear (cl : PivotClosed c) (r : PivotRelations c) :
    PivotCleared c pivotRemoved := by
  have z0 := pivot_empty c
  have z1 := pivot_step cl r z0 80 80 70 2 2 (by decide) (by decide)
  have z2 := pivot_step cl r z1 78 26 49 11 1 (by decide) (by decide)
  have z3 := pivot_step cl r z2 75 75 75 15 1 (by decide) (by decide)
  have z4 := pivot_step cl r z3 79 79 48 6 2 (by decide) (by decide)
  have z5 := pivot_step cl r z4 69 69 78 12 2 (by decide) (by decide)
  have z6 := pivot_step cl r z5 76 68 14 10 2 (by decide) (by decide)
  have z7 := pivot_step cl r z6 67 67 74 12 2 (by decide) (by decide)
  have z8 := pivot_step cl r z7 70 70 25 7 1 (by decide) (by decide)
  have z9 := pivot_step cl r z8 60 60 60 12 2 (by decide) (by decide)
  have z10 := pivot_step cl r z9 58 58 6 6 2 (by decide) (by decide)
  have z11 := pivot_step cl r z10 40 40 40 8 1 (by decide) (by decide)
  exact z11

theorem pivot_last :
    pivotTest (fun i => decide (i%5≠0) || pivotOut pivotRemoved i ||
      pivotOut pivotRemoved (pivotMate 80 i)) 80 = true := by decide

def pivotStart (i : ℕ) : K := if i%5=0 then 1 else 0

theorem pivot_contradiction (cl : PivotClosed c) (r : PivotRelations c)
    (p : ∑ i ∈ Icc 1 80, c i*pivotStart i *
      (c (pivotMate 80 i)*pivotStart (pivotMate 80 i))=1) : False := by
  have a := pivot_clear cl r
  apply one_ne_zero (α:=K)
  refine p.symm.trans (sum_eq_zero ?_)
  intro i hi
  have d := pivot_test pivot_last i hi
  simp only [Bool.or_eq_true,decide_eq_true_eq] at d
  rcases d with (w|w)|w
  · simp [pivotStart,w]
  · rw [a i w,zero_mul,zero_mul]
  rw [a _ w,zero_mul,mul_zero]

end FormalResearch.Discrete.Tight.Packed
