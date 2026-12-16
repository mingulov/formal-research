import FormalResearch.Discrete.PackedPeakMoment

/-!
# All distinct six-returns have the same moment pair up to scale and sign
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Fintype K]

omit [CharP K 3] in
theorem peak_powers (q : Fintype.card K=729) {u : K} (n : u≠0) :
    (u^364=1 ∨ u^364= -1) ∧ (u^146)^10=u^4 ∧ (u^146)^28=u^364*u^84 := by
  have e : u^728=1 := by
    have y := FiniteField.pow_card_sub_one_eq_one u n
    rw [q] at y
    exact y
  refine ⟨sq_eq_one_iff.mp (by rw [← pow_mul];exact e),?_,?_⟩
  · rw [← pow_mul,show 146*10=728*2+4 by decide,pow_add,pow_mul,e,one_pow,one_mul]
  rw [← pow_mul,show 146*28=728*5+(364+84) by decide,pow_add,pow_mul,e,one_pow,
    one_mul,pow_add]

theorem peak_signs (q : Fintype.card K=729) (x : SixReturns K) :
    ∃ z : K, z≠0 ∧
      (((∑ j, x.val j^10)= -z^10 ∧ (∑ j, x.val j^28)=z^28) ∨
       ((∑ j, x.val j^10)=z^10 ∧ (∑ j, x.val j^28)= -z^28)) := by
  obtain ⟨i,p⟩ := six_root (K:=K) (by rw [q];decide)
  obtain ⟨v,z,j,t,a,g,u,w⟩ := six_cover p x.val x.property.1 x.property.2
  have m : (∑ i, x.val i^10)= -(∑ i, x.val i^5)^2 :=
    tally_twice x.val x.property.1 x.property.2 (l:=2) (by decide) (by decide)
  rw [m,w,six_slope g,peak_chart q g,mul_pow,neg_sq,← pow_mul,← pow_mul]
  obtain ⟨d,e,f⟩ := peak_powers q (sub_ne_zero.mpr u)
  have y := mul_ne_zero a (pow_ne_zero 146 (sub_ne_zero.mpr u))
  rcases d with d|d
  · refine ⟨_,y,Or.inl ⟨?_,?_⟩⟩
    · rw [mul_pow,e]
    rw [mul_pow,f,d,one_mul]
  have n : j≠0 := by intro c;simp [c] at g
  refine ⟨_,mul_ne_zero n y,Or.inr ⟨?_,?_⟩⟩
  · rw [mul_pow,mul_pow,(peak_i g).2.2.2.1,e,neg_one_mul]
  rw [mul_pow,mul_pow,(peak_i g).2.2.2.2,one_mul,f,d,neg_one_mul,mul_neg,neg_neg]

end FormalResearch.Discrete.Tight.Packed
