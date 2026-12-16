import FormalResearch.Discrete.PackedPeakSigns

/-!
# One common trace expansion on every six-return
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K] [CharP K 3] [Algebra Trice K]
  (β : K ≃ₗ[Trice] Signal 6) {T : K →+ Trice}

include β in
theorem peak_expand (r : PeakReader T) {f : K → Trice} (p : Grade 2 f) :
    ∃ c : Fin 6 → K, ∀ x : Fin 6 → K, Moments x →
      (∑ i, f (x i))=T (∑ j, stripCoeff x c j) := by
  let g z := f z-f 0
  have d : Grade 2 g := by
    unfold g
    simp only [sub_eq_add_neg]
    exact grade_add p (grade_const _ _)
  obtain ⟨D,_,c,h⟩ := strip_pair β d (show g 0=0 from sub_self _)
  obtain ⟨t,w⟩ := peak_root (K:=K) (orbit_field_size β)
  obtain ⟨a,e⟩ := strip_dual β T (peak_nonzero r w) D
  refine ⟨fun j => -a*c j,?_⟩
  intro x m
  have v : ∑ i, x i=0 := by simpa only [pow_one] using m 1 (by decide)
  have z : ∑ i, f (x i)=∑ i, g (x i) := by
    have k : (6:Trice)=0 := by decide
    simp only [g,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_ofNat,k,zero_mul,sub_zero]
  have y : ∑ i, polyAdd c (x i)*x i=∑ j, stripCoeff x c j := by
    have b := strip_expand x c 1
    simp only [one_mul] at b
    rw [b]
    simp [polyAdd]
  rw [z,norm_sum g d (sub_self _) x v]
  simp only [h,← map_sum]
  rw [y,← e,← map_neg]
  congr 1
  rw [← neg_mul,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [stripCoeff,stripCoeff,mul_assoc]

omit [Algebra Trice K] in
theorem peak_band (q : Fintype.card K=729) (c : Fin 6 → K) (x : Fin 6 → K) (m : Moments x) :
    (∑ j, stripCoeff x c j)=c 2*(∑ i, x i^10)+c 3*(∑ i, x i^28)+c 4*(∑ i, x i^82) := by
  have d : StripGap x 2 := strip_gap m (by intro j h;interval_cases j <;> decide)
  let A : Finset (Fin 6) := {2,3,4}
  have a : (∑ j ∈ A, stripCoeff x c j)=∑ j, stripCoeff x c j := by
    apply sum_subset (subset_univ _)
    intro j _ hj
    by_contra n
    have z := strip_band (k:=6) q d c j n
    exact hj ((show ∀ i : Fin 6, (2 : ℕ) ≤ i.val ∧ i.val + 2 ≤ 6 → i ∈ A by unfold A;decide) j z)
  rw [← a]
  simp only [A,sum_insert (by decide : (2:Fin 6)∉({3,4} : Finset (Fin 6))),
    sum_insert (by decide : (3:Fin 6)∉({4} : Finset (Fin 6))),sum_singleton,← add_assoc]
  rfl

end FormalResearch.Discrete.Tight.Packed
