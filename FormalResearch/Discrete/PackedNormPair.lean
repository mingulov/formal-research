import FormalResearch.Discrete.PackedNormExpand

/-!
# Every biadditive map is a sum of Frobenius products
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K] [Fintype K] {k : ℕ}
  (β : K ≃ₗ[Trice] Signal k)

omit [CharP K 3] [Algebra Trice K] [Fintype K] in
theorem polyAdd_join (c d : Fin k → K) (x : K) :
    polyAdd (c+d) x=polyAdd c x + polyAdd d x := by
  simp only [polyAdd,Pi.add_apply,add_mul,sum_add_distrib]

include β in
theorem norm_pair (B : K → K → K) (p : ∀ x y z, B (x+y) z=B x z+B y z)
    (q : ∀ x y z, B x (y+z)=B x y+B x z) :
    ∃ c : Fin k → Fin k → K, ∀ x y, B x y =
      ∑ i, ∑ j, c i j * (x^(3^i.val) * y^(3^j.val)) := by
  choose u v using fun x : K => norm_expand β (B x) (q x)
  have a : ∀ x y, u (x+y)=u x+u y := by
    intro x y
    apply norm_unique (orbit_field_size β)
    intro z
    rw [polyAdd_join,v,v,v,p]
  choose c t using fun i : Fin k => norm_expand β (fun x => u x i)
    (by intro x y;rw [a];rfl)
  refine ⟨fun i j => c j i,?_⟩
  intro x y
  rw [← v x y,sum_comm (f:=fun i j => c j i * (x^(3^i.val) * y^(3^j.val)))]
  unfold polyAdd
  apply sum_congr rfl
  intro j _
  rw [← t j x,polyAdd,Finset.sum_mul]
  exact sum_congr rfl (fun i _ => mul_assoc _ _ _)

omit [CharP K 3] [Algebra Trice K] [Fintype K] in
theorem norm_diagonal {q : K → Trice} (p : Grade 2 q) (z : q 0=0) :
    ∀ x y, q (x+y) + polar q (x+y) (x+y) =
      (q x + polar q x x) + (q y + polar q y y) := by
  intro x y
  rw [polar_add p z,polar_swap q x (x+y),polar_swap q y (x+y),polar_add p z,
    polar_add p z,polar_swap q y x]
  have h : polar q x y + polar q x y + polar q x y=0 := by
    rw [show ∀ x : Trice, x+x+x=0 by decide]
  have v : q (x+y) = polar q x y + q y + q x := by unfold polar;abel
  rw [v]
  calc
    _ = (q x + polar q x x) + (q y + polar q y y) +
        (polar q x y + polar q x y + polar q x y) := by abel
    _ = _ := by rw [h,add_zero]

end FormalResearch.Discrete.Tight.Packed
