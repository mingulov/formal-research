import FormalResearch.Discrete.PackedSixBudget

/-!
# Exact repair costs in all ternary dimensions for the six-term prefix
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K] [Fintype K]
  {s k t : ℕ} (β : K ≃ₗ[Trice] Signal (2*s))

theorem six_width (a : 2≤s) (f : K → Signal t) (h : SideSafe β 2 f)
    (d : Fin t → ℕ) (p : ∀ i, Grade (d i) (fun x => f x i)) :
    2*s ≤ ∑ i, sixCost (d i) := by
  obtain ⟨x,m,r⟩ := six_exists β a
  exact six_budget β (by decide) x m r f h d p

include β in
theorem six_quadratic_width (a : 2≤s) :
    (∃ σ : K →ₗ[Trice] Signal s, SideSafe β 2 (fun x => σ (x^10)) ∧
      ∀ i, Grade 2 (fun x => σ (x^10) i)) ∧
    (∀ t, ∀ f : K → Signal t, SideSafe β 2 f →
      (∀ i, Grade 2 (fun x => f x i)) → s≤t) ∧
    (∀ t, ∀ f : K → Signal t, (∀ i, Grade 1 (fun x => f x i)) → ¬SideSafe β 2 f) := by
  obtain ⟨σ,h⟩ := twice_common β (by omega)
  refine ⟨⟨σ,h 2 (by decide),trace_power σ 2⟩,?_,?_⟩
  · intro t f u p
    have v := six_width β a f u (fun _ => 2) p
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,show sixCost 2=2 by decide] at v
    omega
  intro t f p u
  have v := six_width β a f u (fun _ => 1) p
  simp [sixCost] at v
  omega

theorem six_free (γ : K ≃ₗ[Trice] Signal k) (u : Odd k ∨ k≤2) (f : K → Signal t) :
    SideSafe γ 2 f := by
  intro x h
  refine six_small γ u x ?_
  funext i
  simpa only [Finset.sum_apply,Fin.append_left,Pi.zero_apply]
    using congrFun h (Fin.castAdd t i)

include β in
/-- For even k≥6 the fifth-power projection costs exactly twice as many
symbols as the best repair by arbitrary quadratic side checks. -/
theorem six_gap (a : 3≤s) :
    (∃ σ : K →ₗ[Trice] Signal (2*s), OrbitSafe β σ 2) ∧
    (∀ t, ∀ σ : K →ₗ[Trice] Signal t, OrbitSafe β σ 2 → 2*s≤t) ∧
    (∃ f : K → Signal s, SideSafe β 2 f ∧ ∀ i, Grade 2 (fun x => f x i)) ∧
    (∀ t, ∀ f : K → Signal t, SideSafe β 2 f →
      (∀ i, Grade 2 (fun x => f x i)) → s≤t) := by
  obtain ⟨v,w⟩ := six_full_width β a
  obtain ⟨⟨σ,h,p⟩,q,_⟩ := six_quadratic_width β (by omega)
  exact ⟨v,w,⟨_,h,p⟩,q⟩

end FormalResearch.Discrete.Tight.Packed
