import FormalResearch.Discrete.PackedNormSeparate

/-!
# Every additive map is represented by a linearized polynomial
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K] [Fintype K] {k : ℕ}
  (β : K ≃ₗ[Trice] Signal k)

omit [Algebra Trice K] [Fintype K] in
theorem polyAdd_add (c : Fin k → K) (x y : K) :
    polyAdd c (x+y)=polyAdd c x+polyAdd c y := by
  simp only [polyAdd,add_pow_char_pow x y 3,mul_add,sum_add_distrib]

omit [CharP K 3] [Fintype K] in
theorem norm_coordinates (f g : K →+ K)
    (e : ∀ i, f (β.symm (Pi.single i 1)) = g (β.symm (Pi.single i 1))) :
    ∀ x, f x=g x := by
  intro x
  have r : ∑ i, Pi.single i (β x i) = β x := by
    funext i; rw [Finset.sum_apply];exact Fintype.sum_pi_single i (β x)
  conv_lhs => rw [← β.symm_apply_apply x,← r,map_sum,map_sum]
  conv_rhs => rw [← β.symm_apply_apply x,← r,map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rcases (show ∀ a : Trice, a=0 ∨ a=1 ∨ a= -1 by decide) (β x i) with a|a|a
  · simp [a]
  · rw [a,e]
  rw [a,show (Pi.single i (-1) : Signal k) = -Pi.single i 1 by
      funext j; by_cases v : j=i <;> simp [v],map_neg,map_neg,map_neg,e]

omit [Algebra Trice K] [Fintype K] in
def additivePoly (c : Fin k → K) : K →+ K where
  toFun := polyAdd c
  map_zero' := by
    unfold polyAdd
    exact sum_eq_zero fun i _ => by rw [zero_pow (by positivity : (3:ℕ)^i.val≠0),mul_zero]
  map_add' := polyAdd_add c

include β in
theorem norm_expand (f : K → K) (p : ∀ x y, f (x+y)=f x+f y) :
    ∃ c : Fin k → K, ∀ x, polyAdd c x=f x := by
  let M := fun c : Fin k → K => fun i : Fin k => polyAdd c (β.symm (Pi.single i 1))
  have h : Function.Injective M := by
    intro c d e
    exact norm_unique (orbit_field_size β)
      (norm_coordinates β (additivePoly c) (additivePoly d) (congrFun e))
  obtain ⟨c,hc⟩ := Finite.surjective_of_injective h
    (fun i => f (β.symm (Pi.single i 1)))
  let g : K →+ K := ⟨⟨f,by simpa using p 0 0⟩,p⟩
  exact ⟨c,norm_coordinates β (additivePoly c) g (congrFun hc)⟩

end FormalResearch.Discrete.Tight.Packed
