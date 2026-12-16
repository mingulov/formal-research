import FormalResearch.Discrete.PackedNormSplit

/-!
# Precisely the safe quadratics, up to affine output changes
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K] [Fintype K]
  {s l : ℕ} (β : K ≃ₗ[Trice] Signal (2*s))

theorem norm_normal_form (h : 2*(3*l-1)=3^s+1) (e : 2 ≤ s)
    (f : K → Signal s) (p : ∀ i, Grade 2 (fun x => f x i)) :
    SideSafe β l f ↔ ∃ c : Signal s, ∃ L : Signal (2*s*(2*l-1)) →+ Signal s,
      ∃ B : normFixed K s ≃+ Signal s, ∀ x,
        f x=c+L (curve β l x)+B (normSymbol β x) := by
  constructor
  · intro a
    obtain ⟨L,D,q,r⟩ := norm_split β h e f p
    obtain ⟨B,v⟩ := norm_canonical β h e f p a
    rw [norm_factor_unique β h r v] at q
    exact ⟨f 0,L,B,q⟩
  rintro ⟨c,L,B,q⟩
  exact (norm_test β h (norm_model β c L B.toAddMonoidHom q)).mpr B.injective

theorem norm_shear (h : 2*(3*l-1)=3^s+1) (e : 2 ≤ s)
    (f g : K → Signal s) (p : ∀ i, Grade 2 (fun x => f x i))
    (q : ∀ i, Grade 2 (fun x => g x i)) (a : SideSafe β l f) (b : SideSafe β l g) :
    ∃ c : Signal s, ∃ L : Signal (2*s*(2*l-1)) →+ Signal s,
      ∃ T : Signal s ≃+ Signal s, ∀ x, f x=c+L (curve β l x)+T (g x) := by
  obtain ⟨u,A,B,y⟩ := (norm_normal_form β h e f p).mp a
  obtain ⟨v,C,D,z⟩ := (norm_normal_form β h e g q).mp b
  let T := D.symm.trans B
  refine ⟨u-T v,A-T.toAddMonoidHom.comp C,T,?_⟩
  intro x
  have w : T (D (normSymbol β x))=B (normSymbol β x) := congrArg B (D.symm_apply_apply _)
  rw [y x,z x,map_add,map_add,w,AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom]
  abel

end FormalResearch.Discrete.Tight.Packed
