import FormalResearch.Discrete.PackedSixCount

/-!
# Exact counts for the actual six-term prefix, including odd dimensions
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K] [Fintype K]
  {s k : ℕ} (β : K ≃ₗ[Trice] Signal (2*s))

omit [CharP K 3] in
theorem six_even (β : K ≃ₗ[Trice] Signal (2*s)) : 8 ∣ Fintype.card K-1 := by
  rw [orbit_field_size β]
  exact trace_multiple (by decide : 8 ∣ 3^2-1) s

theorem six_prefix_count (γ : K ≃ₗ[Trice] Signal k) :
    #{x : Fin 6 → K | ∑ j, curve γ 2 (x j)=0 ∧ Function.Injective x} =
      if Even k then 2*3^k*(3^k-1)*(3^k-9) else 0 := by
  split
  · next e =>
    obtain ⟨s,r⟩ := e
    rw [← two_mul] at r
    subst k
    have a : ∀ x : Fin 6 → K, ∑ j, curve γ 2 (x j)=0 ↔ Moments x :=
      fun x => ⟨curve_moments γ (by decide) x,norm_prefix_zero (l:=2) γ x⟩
    simp_rw [a]
    have c := six_count (six_even γ)
    rw [orbit_field_size γ] at c
    unfold SixReturns at c
    rw [Fintype.card_subtype] at c
    exact c
  next e =>
    obtain ⟨s,r⟩ := Nat.not_even_iff_odd.mp e
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro x b
    obtain ⟨m,f⟩ := (mem_filter.mp b).2
    exact collision x (curve_moments γ (by decide) x m) (by decide)
      (by rw [orbit_field_size γ,r];exact three_odd s) f

include β in
theorem six_exists (a : 2≤s) : Nonempty (SixReturns K) := by
  have c : 9 < Fintype.card K := by
    rw [orbit_field_size β]
    exact lt_of_lt_of_le (by decide : 9 < 3^4) (Nat.pow_le_pow_right (by decide) (by omega))
  rw [← Fintype.card_pos_iff,six_count (six_even β)]
  exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)

theorem six_small (γ : K ≃ₗ[Trice] Signal k) (u : Odd k ∨ k≤2)
    (x : Fin 6 → K) (w : ∑ j, curve γ 2 (x j)=0) : ¬Function.Injective x := by
  intro f
  have p : 0 < #{x : Fin 6 → K | ∑ j, curve γ 2 (x j)=0 ∧ Function.Injective x} := card_pos.mpr
    ⟨x,mem_filter.mpr ⟨mem_univ _,w,f⟩⟩
  rw [six_prefix_count γ] at p
  split at p
  · next e =>
    have t := u.resolve_left (Nat.not_odd_iff_even.mpr e)
    have r := Nat.pow_le_pow_right (by decide : 0<3) t
    rw [Nat.sub_eq_zero_of_le (show 3^k≤9 from r),mul_zero] at p
    omega
  omega

end FormalResearch.Discrete.Tight.Packed
