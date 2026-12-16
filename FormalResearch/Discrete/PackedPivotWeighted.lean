import FormalResearch.Discrete.PackedPivotRow

/-!
# Weighted extraction in the scale variable
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Fintype K] {c : ℕ → K} {y : ℕ}

def PivotSafe (c : ℕ → K) :=
  ∀ v z, z≠0 → (pivotPoly (fun m => c m*pivotRow m v) z)^2=1

theorem pivot_weighted (q : Fintype.card K=81) (s : PivotSafe c) (a : y≤160) (v : K) :
    ∑ i ∈ Icc 1 80, c i*pivotRow i v *
      (c (pivotMate y i)*pivotRow (pivotMate y i) v) =
    if 80∣y then 1 else 0 := by
  have r : ∑ z : K, z^(240-y)*(pivotPoly (fun m => c m*pivotRow m v) z)^2 =
      ∑ z : K, z^(240-y) := by
    apply sum_congr rfl
    intro z _
    by_cases b : z=0
    · rw [b,zero_pow (by omega : 240-y≠0),zero_mul]
    rw [s v z b,mul_one]
  rw [pivot_square_read q _ a,pivot_power_sum q (by omega)] at r
  simp only [show 80∣240-y ↔ 80∣y by omega] at r
  by_cases t : 80∣y <;> simpa [t] using r

theorem pivot_at_zero (q : Fintype.card K=81) (s : PivotSafe c) :
    ∑ i ∈ Icc 1 80, c i*pivotStart i *
      (c (pivotMate 80 i)*pivotStart (pivotMate 80 i))=1 := by
  have r := pivot_weighted q s (by decide : 80≤160) 0
  rw [if_pos (dvd_refl _)] at r
  refine Eq.trans ?_ r
  exact sum_congr rfl fun i hi => by rw [pivot_start hi,pivot_start (pivot_mate _ _)]

end FormalResearch.Discrete.Tight.Packed
