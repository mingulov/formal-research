import FormalResearch.Discrete.PackedTowerStep

/-!
# A tower of ternary fibre restrictions
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K] [Fintype K]
  {l k a t : ℕ}

theorem tower_descend (β : K ≃ₗ[Trice] Signal k) (u : a≤k) (f : K → Signal t)
    (d : Fin t → ℕ) (p : ∀ i, Grade (d i) (fun x => f x i))
    (h : SideSafe β (3^a*l) f) :
    ∃ (Q : K →+ Signal a) (g : K → Signal t), Shield l Q g ∧
      ∀ i, Grade (d i-2*a) (fun x => g x i) := by
  induction a generalizing l with
  | zero =>
    rw [pow_zero,one_mul] at h
    exact ⟨_,f,side_shield β f h,by simpa using p⟩
  | succ a ih =>
    rw [pow_succ,mul_assoc] at h
    obtain ⟨P,y,h',p'⟩ := ih (by omega) h
    obtain ⟨Q,z,r,q⟩ := h'.step β P y (fun i => d i-2*a) p' (by omega)
    exact ⟨Q,z,r,fun i => by rw [show d i-2*(a+1)=d i-2*a-2 by omega];exact q i⟩

end FormalResearch.Discrete.Tight.Packed
