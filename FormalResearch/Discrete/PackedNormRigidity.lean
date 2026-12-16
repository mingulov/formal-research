import FormalResearch.Discrete.PackedNormTest

/-!
# Classification at and above the optimal quadratic width
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K] [Fintype K] {s l t : ℕ}
  (β : K ≃ₗ[Trice] Signal (2*s))

theorem norm_classify (h : 2*(3*l-1)=3^s+1) (e : 2 ≤ s)
    (f : K → Signal t) (p : ∀ i, Grade 2 (fun x => f x i)) :
    ∃! B : normFixed K s →+ Signal t, FactorsOn β l f B ∧
      (SideSafe β l f ↔ Function.Injective B) := by
  obtain ⟨B,q⟩ := norm_factor β h e f p
  exact ⟨B,⟨q,norm_test β h q⟩,fun _ r => norm_factor_unique β h r.1 q⟩

theorem norm_canonical (h : 2*(3*l-1)=3^s+1) (e : 2 ≤ s)
    (f : K → Signal s) (p : ∀ i, Grade 2 (fun x => f x i)) (a : SideSafe β l f) :
    ∃ B : normFixed K s ≃+ Signal s, FactorsOn β l f B.toAddMonoidHom := by
  obtain ⟨B,q,r⟩ := (norm_classify β h e f p).exists
  have j := r.mp a
  have w : Fintype.card (Signal s) ≤ Fintype.card (normFixed K s) := by
    rw [show Fintype.card (Signal s)=3^s by
      unfold Signal;rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]]
    exact norm_fixed_large (orbit_field_size β)
  have y := (Fintype.bijective_iff_injective_and_card B).mpr
    ⟨j,le_antisymm (Fintype.card_le_of_injective B j) w⟩
  exact ⟨AddEquiv.ofBijective B y,q⟩

theorem norm_same (h : 2*(3*l-1)=3^s+1) (e : 2 ≤ s)
    (f g : K → Signal s) (p : ∀ i, Grade 2 (fun x => f x i))
    (q : ∀ i, Grade 2 (fun x => g x i)) (a : SideSafe β l f) (b : SideSafe β l g) :
    ∃ T : Signal s ≃+ Signal s, ∀ x : Fin (3*l) → K, Moments x →
      ∑ i, f (x i)=T (∑ i, g (x i)) := by
  obtain ⟨B,z⟩ := norm_canonical β h e f p a
  obtain ⟨D,v⟩ := norm_canonical β h e g q b
  refine ⟨D.symm.trans B,?_⟩
  intro x w
  rw [z x w,v x w]
  exact (congrArg B (D.symm_apply_apply _)).symm

end FormalResearch.Discrete.Tight.Packed
