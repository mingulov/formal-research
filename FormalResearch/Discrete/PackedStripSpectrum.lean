import FormalResearch.Discrete.PackedStripNorm

/-!
# The full distribution depends only on one additive map
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K] [CharP K 3] [Algebra Trice K]
  {s t l : ℕ} (β : K ≃ₗ[Trice] Signal (2*s))

theorem strip_realized (h : 2*(3*l-1)=3^s+1) (p : 2≤s) {f : K → Signal t}
    {B : normFixed K s →+ Signal t} (e : FactorsOn β l f B) (x : StripReturns K l)
    (b : Signal t) :
    stripMass (stripSamples x.val f) b + 3^s*stripWeight 0 b =
      (3^s+1)*stripMass B b := by
  have a : stripSamples x.val f=fun y => B (stripNorm β x.val y) :=
    funext fun y => e _ (six_scale x.property.1 y)
  rw [a]
  exact strip_norm_fiber β h p x B b

theorem strip_spectrum (h : 2*(3*l-1)=3^s+1) (p : 2≤s) {f : K → Signal t}
    (g : ∀ i, Grade 2 (fun x => f x i)) :
    ∃! B : normFixed K s →+ Signal t,
      FactorsOn β l f B ∧ ∀ x : StripReturns K l, ∀ b : Signal t,
        #{z : K | ∑ i, f (z*x.val i)=b} + 3^s*(if 0=b then 1 else 0) =
          (3^s+1)*#{a | B a=b} := by
  obtain ⟨B,u⟩ := norm_factor β h p f g
  refine ⟨B,⟨u,?_⟩,fun _ a => norm_factor_unique β h a.1 u⟩
  intro x b
  have y := strip_realized β h p u x b
  rw [strip_mass,strip_mass] at y
  exact y

theorem strip_order_exact (h : 2*(3*l-1)=3^s+1) (p : 2≤s) {f : K → Signal t}
    {B : normFixed K s →+ Signal t} (e : FactorsOn β l f B) :
    (3^(2*s)-1)*stripMiss l f + (3^s+1)*Fintype.card (StripReturns K l) =
      Fintype.card (StripReturns K l)*((3^s+1)*#{a | B a=0}) := by
  have a := sum_congr (s₁:=univ) rfl (fun x _ => strip_realized β h p e x 0)
  rw [sum_add_distrib,strip_orbit,orbit_field_size β,sum_const,card_univ,nsmul_eq_mul,
    Nat.cast_id,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,strip_mass,stripWeight,
    if_pos rfl,mul_one] at a
  rw [← a]
  ring

end FormalResearch.Discrete.Tight.Packed
