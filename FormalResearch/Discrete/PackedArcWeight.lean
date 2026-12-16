import FormalResearch.Discrete.PackedArcRow

/-!
# Character extraction in the scale variable
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Fintype K] {c : ℕ → K} {y : ℕ}

def ArcSafe (c : ℕ → K) :=
  ∀ v z, z≠0 → (arcPoly (fun m => c m*arcRow m v) z)^2=1

theorem arc_weighted (q : Fintype.card K=729) (s : ArcSafe c) (a : y≤1456) (v : K) :
    ∑ i ∈ Icc 1 728, c i*arcRow i v *
      (c (arcMate y i)*arcRow (arcMate y i) v) =
    if 728∣y then 1 else 0 := by
  have r : ∑ z : K, z^(2184-y)*(arcPoly (fun m => c m*arcRow m v) z)^2 =
      ∑ z : K, z^(2184-y) := by
    apply sum_congr rfl
    intro z _
    by_cases b : z=0
    · rw [b,zero_pow (by omega : 2184-y≠0),zero_mul]
    rw [s v z b,mul_one]
  rw [arc_square_read q _ a,arc_power_sum q (by omega)] at r
  simp only [show 728∣2184-y ↔ 728∣y by omega] at r
  by_cases t : 728∣y <;> simpa [t] using r

end FormalResearch.Discrete.Tight.Packed
