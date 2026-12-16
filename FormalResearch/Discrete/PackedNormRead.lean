import FormalResearch.Discrete.PackedNormRigidity

/-!
# Additive recovery from the low-power prefix and the norm
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K] [Fintype K]
  {s l m i j : ℕ} (β : K ≃ₗ[Trice] Signal (2*s))

abbrev normGraph (K : Type) [Field K] [CharP K 3] (s l : ℕ) :=
  Signal (2*s*(2*l-1)) × normFixed K s

def normPoint (l : ℕ) (x : K) : normGraph K s l :=
  (curve β l x,normSymbol β x)

theorem norm_read (d : 1 ≤ m) (e : m < 3*l-1) (c : m%3≠0) :
    ∃ A : normGraph K s l →+ K, ∀ x, A (normPoint β l x)=x^m := by
  let i : Fin (2*l-1) := ⟨m-m/3-1,by omega⟩
  have v : powerIndex i.val=m := by unfold i powerIndex;simp only;omega
  let w := fun y : normGraph K s l => fun j => y.1 ((grid (2*s) (2*l-1)).symm (i,j))
  let A : normGraph K s l →+ K := ⟨⟨fun y => β.symm (w y),β.symm.map_zero⟩,
    fun x y => β.symm.map_add (w x) (w y)⟩
  refine ⟨A,?_⟩
  intro x
  change β.symm (w (normPoint β l x)) = _
  have t : w (normPoint β l x)=β (x^m) := by
    funext j
    simp only [w,normPoint,curve,Equiv.apply_symm_apply,v]
  rw [t,β.symm_apply_apply]

theorem norm_lift_power (h : 2*(3*l-1)=3^s+1) (e : 2 ≤ s)
    (r : i≤s) :
    ∃ A : normGraph K s l →+ K, ∀ x, A (normPoint β l x)=x^(3^i+1) := by
  rcases r.eq_or_lt with rfl|t
  · exact ⟨⟨⟨fun x => (x.2:K),rfl⟩,fun _ _ => rfl⟩,fun x => rfl⟩
  have c : (3^i+1)%3≠0 := by
    cases i with
    | zero => decide
    | succ i => rw [pow_succ];omega
  exact norm_read β (Nat.le_add_left _ _) (norm_small h e t) c

end FormalResearch.Discrete.Tight.Packed
