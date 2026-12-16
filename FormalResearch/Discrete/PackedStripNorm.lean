import FormalResearch.Discrete.PackedStripFull

/-!
# Exact target multiplicities for the fixed-field norm family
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
theorem strip_safe (h : 2*(3*l-1)=3^s+1) (p : 2≤s) :
    ∃ f : K → Signal s, (∀ j, Grade 2 (fun x => f x j)) ∧ SideSafe β l f := by
  obtain ⟨σ,y⟩ := twice_common β (by omega)
  have t := y l (by by_contra! v;rw [show l=0 by omega] at h;simp at h)
  rw [h] at t
  exact ⟨_,trace_power σ s,t⟩

include β in
theorem strip_fixed (h : 2*(3*l-1)=3^s+1) (p : 2≤s) : Fintype.card (normFixed K s)=3^s := by
  obtain ⟨f,g,d⟩ := strip_safe β h p
  obtain ⟨B,_⟩ := norm_canonical β h p f g d
  exact (Fintype.card_congr B.toEquiv).trans (strip_card s)

def stripNorm (x : Fin (3*l) → K) (z : K) := ∑ i, normSymbol (s:=s) β (z*x i)

theorem strip_norm (x : Fin (3*l) → K) (z : K) :
    (stripNorm β x z : K) = z^(3^s+1)*((∑ i, normSymbol (s:=s) β (x i)) : normFixed K s) := by
  unfold stripNorm normSymbol
  rw [norm_total,norm_total,mul_sum]
  exact sum_congr rfl fun _ _ => mul_pow _ _ _

theorem strip_norm_fiber (h : 2*(3*l-1)=3^s+1) (p : 2≤s)
    (x : StripReturns K l) (B : normFixed K s →+ Signal t) (b : Signal t) :
    stripMass (fun z => B (stripNorm β x.val z)) b + 3^s*stripWeight 0 b =
      (3^s+1)*stripMass B b := by
  have a : (((∑ i, normSymbol (s:=s) β (x.val i)) : normFixed K s) : K)≠0 := fun e =>
    norm_distinct β h x.val x.property.1 x.property.2 (Subtype.ext e)
  have y (z : K) : stripNorm β x.val z=0 ↔ z=0 := by
    constructor
    · intro e
      by_contra d
      have u : (stripNorm β x.val z : K)=0 := congrArg Subtype.val e
      rw [strip_norm] at u
      exact mul_ne_zero (pow_ne_zero _ d) a u
    rintro rfl
    apply Subtype.ext
    rw [strip_norm,zero_pow (by positivity : (3:ℕ)^s+1≠0),zero_mul]
    rfl
  have d (z w) (e : stripNorm β x.val z=stripNorm β x.val w) :
      z^(3^s+1)=w^(3^s+1) := by
    have t := congrArg (fun a : normFixed K s => (a : K)) e
    rw [strip_norm,strip_norm] at t
    exact mul_right_cancel₀ a t
  have q : Fintype.card K=(3^s)^2 := by rw [orbit_field_size β,← pow_mul,mul_comm s 2]
  simpa only [map_zero] using strip_full q (strip_fixed β h p) _ y d B b

end FormalResearch.Discrete.Tight.Packed
