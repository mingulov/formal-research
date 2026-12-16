import FormalResearch.Discrete.PackedSixFour

/-!
# Two fifth-power readings are optimal in dimension four
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K] [Fintype K]
  {b : ℕ} (β : K ≃ₗ[Trice] Signal 4)

theorem six_four_lower (σ : K →ₗ[Trice] Signal b) (h : OrbitSafe β σ 2) : 2≤b := by
  have v : 5 ∣ Fintype.card K-1 := by rw [orbit_field_size β];decide
  have a := trace_linear_bound β σ (by decide : 5 ∣ 3^2+1)
    (orbit_exclude β σ (by decide) v h)
  omega

include β in
theorem six_four_width :
    (∃ σ : K →ₗ[Trice] Signal 2, OrbitSafe β σ 2) ∧
    ∀ t, ∀ σ : K →ₗ[Trice] Signal t, OrbitSafe β σ 2 → 2≤t := by
  refine ⟨?_,fun _ σ => six_four_lower β σ⟩
  obtain ⟨z,h⟩ := orbit_generator K
  have c := orbit_field_size β
  have d : (z:K)^16≠1 := by
    intro e
    have g : z^16=1 := Units.ext (by simpa only [Units.val_pow_eq_pow_val,Units.val_one] using e)
    have r := Nat.le_of_dvd (by decide : 0<16) (orderOf_dvd_iff_pow_eq_one.mpr g)
    rw [h,c] at r
    omega
  obtain ⟨n,p,L,f⟩ := six_quotient c 2
  let σ := L.comp (LinearMap.mulLeft Trice (z:K))
  have u : OrbitSafe β σ 2 := by
    rw [six_safe_four]
    intro w e y
    have a : w≠0 := by intro v;simp [v] at e
    obtain ⟨t,b⟩ := (f ((z:K)*w)).mp y
    have m := six_anti (show Fintype.card K=81 from c) _ t b (mul_ne_zero z.ne_zero a)
    rw [mul_pow,e,mul_one] at m
    exact d m
  have r : n=2 := Nat.le_antisymm (show n≤2 from p) (six_four_lower β σ u)
  subst n
  exact ⟨σ,u⟩

end FormalResearch.Discrete.Tight.Packed
