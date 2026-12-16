import FormalResearch.Discrete.PackedStripSharp

/-!
# Exact minimum at every side width in the norm family
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K] [CharP K 3] [Algebra Trice K]
  {s t l : ℕ} (β : K ≃ₗ[Trice] Signal (2*s))

include β in
theorem strip_minimum (h : 2*(3*l-1)=3^s+1) (p : 2≤s) (d : t≤s) :
    (∃ f : K → Signal t, (∀ j, Grade 2 (fun z => f z j)) ∧
      ∀ x : StripReturns K l, 3^t*(#{z : K | ∑ i, f (z*x.val i)=0}+3^s)=(3^s+1)*3^s) ∧
    ∀ f : K → Signal t, (∀ j, Grade 2 (fun z => f z j)) →
      ∀ x : StripReturns K l, (3^s+1)*3^s≤3^t*(#{z : K | ∑ i, f (z*x.val i)=0}+3^s) := by
  constructor
  · obtain ⟨f,g,B,e,t⟩ := strip_truncate β h p d
    refine ⟨f,g,?_⟩
    intro x
    have a := (strip_attain_iff β h p e x).mpr t
    rw [strip_mass] at a
    exact a
  intro f g x
  have a : StripGap x.val s := strip_gap x.property.1 (by
    intro j y
    rw [Fintype.card_fin]
    exact (show ∀ a b : ℕ, a<b-1 → a+2≤b by omega) _ _ (norm_small h p y))
  have w := strip_scale β (Fintype.card_fin _) x.property.1 a g
  rw [two_mul,pow_add] at w
  apply Nat.le_of_mul_le_mul_left _ (by positivity : (0:ℕ)<3^s)
  convert w using 1 <;> ring

include β in
theorem strip_witness (h : 2*(3*l-1)=3^s+1) :
    Nonempty (StripReturns K l) := by
  let y := normSymbol (s:=s) β 1
  have e : y≠0 := by
    intro d
    have t : (1:K)^(3^s+1)=0 := congrArg Subtype.val d
    simp at t
  obtain ⟨x,u,m,_⟩ := norm_realize (orbit_field_size β) h y e
  exact ⟨⟨x,m,u⟩⟩

end FormalResearch.Discrete.Tight.Packed
