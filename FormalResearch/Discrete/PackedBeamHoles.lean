import FormalResearch.Discrete.PackedBeamCenter

/-!
# The exact support constraint on power sums
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] {x : Fin 6 → K} {B C : K}

omit [CharP K 3] in
theorem beam_holes (p : BeamCentered x B C) (a : ℕ) (h : a<5+6*(a%5)) :
    ∑ i, x i^a=0 := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases e : a≤4
    · exact p.moments a (by rw [Fintype.card_fin];omega)
    have w : 6≤a := by omega
    have y : (∑ i, x i^a) + B*(∑ i, x i^(a-5)) + C*(∑ i, x i^(a-6))=0 := by
      rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
      apply sum_eq_zero
      intro i _
      rw [show x i^a=x i^6*x i^(a-6) by rw [← pow_add,Nat.add_sub_of_le w],
        show x i^(a-5)=x i*x i^(a-6) by rw [← pow_succ',show a-6+1=a-5 by omega]]
      linear_combination x i^(a-6) * p.equation i
    rw [ih (a-5) (by omega) (by omega),ih (a-6) (by omega) (by omega),
      mul_zero,mul_zero,add_zero,add_zero] at y
    exact y

theorem beam_difference (p : BeamCentered x B C) {i j : Fin 6} (n : i≠j) :
    (x j-x i)^2*(x j+x i)^3= -B := by
  have v : x j-x i≠0 := sub_ne_zero.mpr (fun y => n (p.injective y.symm))
  apply mul_left_cancel₀ v
  rw [← mul_assoc,← pow_succ',sub_pow_char (p:=3),add_pow_char _ _ 3]
  linear_combination p.equation j - p.equation i

end FormalResearch.Discrete.Tight.Packed
