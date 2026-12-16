import FormalResearch.Discrete.PackedStripSpan

/-!
# Sharpness in every proper finite extension
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Fintype K] [Algebra Trice K]
  {s l k : ℕ} (β : K ≃ₗ[Trice] Signal k)

include β in
theorem strip_edge (h : 2*(3*l-1)=3^s+1) (p : 2≤s) (d : 2*s∣k) (a : 2*s<k) :
    ∃ x : StripReturns K l, ∃ g : K → Signal (s+1), (∀ i, Grade 2 (fun z => g z i)) ∧
      ∀ b : Trice, ∀ y : Signal s,
        ((∃ z, stripSamples x.val g z=Fin.cons b y) ↔ (y=0 → b=0)) := by
  let F := GaloisField 3 (2*s)
  let : Fintype F := Fintype.ofFinite _
  have z : 2*s≠0 := by omega
  let γ := (Module.finBasisOfFinrankEq Trice F (GaloisField.finrank 3 z)).equivFun
  have m : Module.finrank Trice K=k := by
    have v := FiniteField.pow_finrank_eq_card 3 K
    rw [orbit_field_size β] at v
    exact Nat.pow_right_injective (by decide : 2≤3) v
  obtain ⟨E⟩ : Nonempty (F →ₐ[Trice] K) :=
    FiniteField.nonempty_algHom_of_finrank_dvd (by
      rw [m,show Module.finrank Trice F=2*s from GaloisField.finrank 3 z];exact d)
  apply strip_holes γ β E.toRingHom _ h p
  intro q
  have u := Fintype.card_le_of_surjective _ q
  rw [orbit_field_size β,orbit_field_size γ] at u
  exact (Nat.pow_lt_pow_right (by decide : 1<3) a).not_ge u

include β in
/-- Every quadratic scale image at width at most s is an additive subgroup.
The very next width admits a packet missing exactly two points. -/
theorem strip_boundary (h : 2*(3*l-1)=3^s+1) (p : 2≤s) (d : 2*s∣k) (a : 2*s<k) :
    (∀ x : StripReturns K l, ∀ t≤s, ∀ f : K → Signal t,
      (∀ i, Grade 2 (fun z => f z i)) →
      ∃ U : AddSubgroup (Signal t), (U : Set (Signal t))=Set.range (stripSamples x.val f)) ∧
    (∃ x : StripReturns K l, ∃ g : K → Signal (s+1), (∀ i, Grade 2 (fun z => g z i)) ∧
      ¬∃ U : AddSubgroup (Signal (s+1)),
        (U : Set (Signal (s+1)))=Set.range (stripSamples x.val g)) := by
  constructor
  · intro x t e f v
    have r : StripGap x.val s := strip_gap x.property.1 (by
      intro j y
      rw [Fintype.card_fin]
      exact (show ∀ a b : ℕ, a<b-1 → a+2≤b by omega) _ _ (norm_small h p y))
    exact strip_subspace β (Fintype.card_fin _) x.property.1 r e v
  obtain ⟨x,g,u,w⟩ := strip_edge β h p d a
  exact ⟨x,g,u,strip_not_additive p _ w⟩

end FormalResearch.Discrete.Tight.Packed
