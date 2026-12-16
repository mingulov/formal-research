import FormalResearch.Discrete.PackedNormPair

/-!
# The sum of a quadratic depends only on its second moments
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K ι : Type} [Field K] [CharP K 3] [Algebra Trice K] [Fintype K] {k l : ℕ}
  (β : K ≃ₗ[Trice] Signal k)

omit [CharP K 3] [Algebra Trice K] [Fintype K] in
theorem norm_sum [Fintype ι] (q : K → Trice) (p : Grade 2 q) (z : q 0=0)
    (x : ι → K) (w : ∑ a, x a=0) :
    ∑ a, q (x a) = - ∑ a, polar q (x a) (x a) := by
  let g : K →+ Trice :=
    ⟨⟨fun y => q y+polar q y y,by simp only [z,polar_zero z,zero_add]⟩,norm_diagonal p z⟩
  have t := map_sum g x univ
  rw [w,map_zero,eq_comm] at t
  change ∑ a, (q (x a) + polar q (x a) (x a))=0 at t
  rw [sum_add_distrib] at t
  exact eq_neg_of_add_eq_zero_left t

include β in
theorem norm_aggregate (q : K → Trice) (p : Grade 2 q) :
    ∃ c : Fin k → Fin k → K, ∀ x : Fin (3*l) → K,
      (∑ a, x a)=0 → algebraMap Trice K (∑ a, q (x a)) =
        - ∑ i, ∑ j, c i j * (∑ a, x a^(3^i.val)*x a^(3^j.val)) := by
  let f := fun y => q y-q 0
  have z : f 0=0 := sub_self _
  have d : Grade 2 f := by
    unfold f
    simp only [sub_eq_add_neg]
    exact grade_add p (grade_const _ _)
  let B := fun x y => algebraMap Trice K (polar f x y)
  have a : ∀ x y t, B (x+y) t=B x t+B y t := by
    intro x y t;unfold B;rw [polar_add d z,map_add]
  have b : ∀ x y t, B x (y+t)=B x y+B x t := by
    intro x y t
    unfold B
    rw [polar_swap f x (y+t),polar_add d z,map_add,polar_swap f y x,polar_swap f t x]
  obtain ⟨c,u⟩ := norm_pair β B a b
  refine ⟨c,?_⟩
  intro x w
  have r := norm_sum f d z x w
  have e : (∑ j, q (x j)) = ∑ j, f (x j) := by
    simp only [f,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_mul,Nat.cast_ofNat,show (3:Trice)=0 by decide,zero_mul,sub_zero]
  rw [e,r,map_neg,map_sum]
  congr 1
  change (∑ j, B (x j) (x j)) = _
  simp only [u]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun j _ => (mul_sum _ _ _).symm

end FormalResearch.Discrete.Tight.Packed
