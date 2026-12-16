import FormalResearch.Discrete.PackedDefectPower

/-!
# Every center misses a number of slopes congruent to one modulo three
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K] [Algebra Trice K]
  (β : K ≃ₗ[Trice] Signal 4) {u : Kˣ} {f : K → Trice}

include β in
theorem defect_square (r : orderOf u=5) (p : Grade 3 f) (v : K) :
    ∑ a, defectOrbit u f a v ^ 2=0 := by
  have q : Fintype.card K=81 := orbit_field_size β
  let g := packet u 5 (fun x => f (x+v))
  have h : Grade 3 g := packet_grade (grade_shift p v) u 5
  have m : Grade 6 (fun z => g z ^ 2) := by
    simp only [sq]
    exact grade_mul h h
  have e := grade_sum (by decide : 6 < 2*4) (grade_pull m β.symm (map_add _))
  have d : ∑ z, g z ^ 2=0 := (Equiv.sum_comp β.symm.toEquiv (fun z => g z^2)).symm.trans e
  exact (mul_eq_zero.mp ((defect_packet_count q r f v).symm.trans d)).resolve_left
    (by decide : (5:Trice)≠0)

include β in
theorem defect_columns (r : orderOf u=5) (p : Grade 3 f) (v : K) :
    #{a : DefectSlope K | defectOrbit u f a v=0} % 3 = 1 := by
  let G (a) := defectOrbit u f a v
  have h : ((#{a | G a=0} : ℕ) : Trice)=1 := by
    calc
      _ = ∑ a, (if G a=0 then (1:Trice) else 0) := by rw [sum_boole]
      _ = ∑ a, (1-G a^2) := sum_congr rfl fun a _ =>
        (show ∀ t : Trice, (if t=0 then (1:Trice) else 0)=1-t^2 by decide) (G a)
      _ = 1 := by
        rw [sum_sub_distrib,show ∑ a, G a^2=0 from defect_square β r p v,
          sum_const,card_univ,defect_slope_count (orbit_field_size β)]
        decide
  rw [← ZMod.val_natCast,h]
  rfl

end FormalResearch.Discrete.Tight.Packed
