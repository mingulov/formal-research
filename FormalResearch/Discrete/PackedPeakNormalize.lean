import FormalResearch.Discrete.PackedPeakPolar

/-!
# Independent radical vectors force a normalized root pair
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Fintype K] [Algebra Trice K]
  {A B : K} {T : K →+ Trice}

omit [Algebra Trice K] [Fintype K] [CharP K 3] in
theorem peak_choice (S : Finset K) (h : 4≤S.card) :
    ∃ x ∈ S, x≠0 ∧ ∃ z ∈ S, z≠0 ∧ z≠x ∧ z≠ -x := by
  obtain ⟨x,g,n⟩ : ∃ x ∈ S, x≠0 := by
    by_contra! w
    have a := card_le_card (show S⊆{(0:K)} from fun y hy => mem_singleton.mpr (w y hy))
    rw [card_singleton] at a
    omega
  refine ⟨x,g,n,?_⟩
  by_contra! w
  have a : S⊆{0,x,-x} := by
    intro y hy
    simp only [mem_insert,mem_singleton]
    exact or_iff_not_imp_left.mpr fun v => or_iff_not_imp_left.mpr fun u => w y hy v u
  have b := card_le_card a
  have c := card_insert_le (0:K) {x,-x}
  have d := card_insert_le x {-x}
  rw [card_singleton] at d
  omega

theorem peak_normalize (q : Fintype.card K=729) (p : PeakReader T) (d : B^27=B)
    (e : stripMass (peakForm T A B) 0<225) :
    ∃ x y : K, x≠0 ∧ y^3≠y ∧
      peakLinear (A*x^10) (B*x^28) 1=0 ∧ peakLinear (A*x^10) (B*x^28) y=0 := by
  have r := peak_gap q (peak_grade T A B) (by simp [peakForm])
    (by intro y;rw [peakForm,peakForm,show (-y)^10=y^10 by ring,
      show (-y)^28=y^28 by ring]) e
  obtain ⟨x,u,n,z,w,a,b,c⟩ := peak_choice _ r
  refine ⟨x,z/x,n,?_,?_,?_⟩
  · intro v
    have g : z/x*( (z/x)^2-1)=0 := by
      rw [mul_sub,← pow_succ',v,mul_one,sub_self]
    rw [mul_eq_zero,sub_eq_zero,sq_eq_one_iff] at g
    rcases g with t|t|t
    · exact div_ne_zero a n t
    · exact b ((div_eq_one_iff_eq n).mp t)
    exact c (by simpa only [neg_one_mul] using (div_eq_iff n).mp t)
  · rw [peak_linear_scale q,mul_one,peak_radical q p d u,mul_zero]
  rw [peak_linear_scale q,mul_div_cancel₀ _ n,peak_radical q p d w,mul_zero]

end FormalResearch.Discrete.Tight.Packed
