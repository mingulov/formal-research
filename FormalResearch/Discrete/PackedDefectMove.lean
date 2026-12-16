import FormalResearch.Discrete.PackedDefectShift

/-!
# A nonconstant aggregate misses at least a quarter of all returns
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K] [Fintype K]
  (β : K ≃ₗ[Trice] Signal 4) {u : Kˣ} {f : K → Trice}

include β in
theorem defect_move (r : orderOf u=5) (p : Grade 3 f) (b : DefectSlope K)
    (w : K) (v : defectOrbit u f b w≠defectOrbit u f b 0) :
    720*324 ≤ defectTotal f := by
  have q : Fintype.card K=81 := orbit_field_size β
  obtain ⟨B,e⟩ := defect_shift β r p w
  have d : B (defectRoot b) ≠ 0 := by
    intro y
    apply v
    simpa only [y,zero_add,add_zero] using e b 0
  let S := univ.filter (fun a : DefectSlope K => ¬B (defectRoot a)=0)
  have n : 12≤S.card := by
    have h := card_filter_add_card_filter_not (s:=univ)
      (fun a : DefectSlope K => B (defectRoot a)=0)
    rw [card_univ,defect_slope_count q] at h
    have t := defect_kernel q B ⟨b,d⟩
    unfold S
    omega
  have l (a) (m : a ∈ S) : defectSlice u f a = 27 := by
    have h := defect_affine_count (defectOrbit u f a) w (mem_filter.mp m).2 (e a)
    rw [q] at h
    unfold defectSlice
    omega
  rw [defect_count q r]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∑ _a ∈ S, 27 := by rw [sum_const,nsmul_eq_mul,Nat.cast_id];omega
    _ = ∑ a ∈ S, defectSlice u f a := (sum_congr rfl l).symm
    _ ≤ _ := sum_le_sum_of_subset (subset_univ S)

end FormalResearch.Discrete.Tight.Packed
