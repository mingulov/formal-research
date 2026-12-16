import FormalResearch.Discrete.PackedSixDeterminant

/-!
# Every nonzero fifth moment occurs above dimension four
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K] [Fintype K]
  {k s b : ℕ} (β : K ≃ₗ[Trice] Signal (2*s))

omit [CharP K 3] [Algebra Trice K] [Fintype K] in
theorem six_nonzero_slope (x : SixReturns K) : ∑ a, x.val a ^ 5 ≠ 0 :=
  (odd_slope x.val x.property.1 0).symm.trans_ne (trace_slope x.val 0 x.property.2)

include β in
theorem six_all_slopes (p : 3≤s) (w r : K) (u : w ≠ 0) :
    ∃ x : SixReturns K, ∑ j, x.val j ^ 5=w ∧ x.val 0=r := by
  obtain ⟨i,h⟩ := six_root (six_even β)
  have e : ¬(2*s ∣ 2*2) := fun b => (Nat.le_of_dvd (by decide : 0<2*2) b).not_gt (by omega)
  obtain ⟨y,t,q,v⟩ := six_twist β (j:=2) e (w^2)⁻¹
  change t^9-t=(w^2)⁻¹*y^10 at v
  have a : t^9 ≠ t := sub_ne_zero.mp (v.trans_ne
    (mul_ne_zero (inv_ne_zero (pow_ne_zero _ u)) (pow_ne_zero _ q)))
  let z := -w/y^4
  have n : z ≠ 0 := div_ne_zero (neg_ne_zero.mpr u) (pow_ne_zero _ q)
  refine ⟨⟨sixChart (r-z) z i t,six_chart h _ _ _,(six_distinct h _ _ _).mpr ⟨n,a⟩⟩,?_,?_⟩
  · change ∑ j, sixChart (r-z) z i t j ^ 5=w
    rw [six_slope h,v]
    unfold z
    field_simp
  change sixChart (r-z) z i t 0=r
  rw [six_scale_read,add_sub_cancel]

omit [Fintype K] in
theorem six_projection (γ : K ≃ₗ[Trice] Signal k) (σ : K →ₗ[Trice] Signal b) :
    OrbitSafe γ σ 2 ↔ ∀ x : SixReturns K, σ (∑ a, x.val a ^ 5) ≠ 0 := by
  constructor
  · intro t x h
    exact t _ (orbit_encode γ σ (l:=2) (b:=5) (by decide) x.val x.property.1 h) x.property.2
  intro h x w i
  have f : ∑ j, curve γ 2 (x j)=0 := by
    funext u
    simpa only [Finset.sum_apply,oddCurve,Fin.append_left,Pi.zero_apply]
      using congrFun w (Fin.castAdd b u)
  refine h ⟨x,curve_moments γ (by decide) x f,i⟩ ?_
  change σ (∑ a, x a ^ 5)=0
  rw [map_sum]
  funext u
  simpa only [Finset.sum_apply,oddCurve,Fin.append_right,Pi.zero_apply]
    using congrFun w (Fin.natAdd (k*(2*2-1)) u)

theorem six_safe_iff (p : 3≤s) (σ : K →ₗ[Trice] Signal b) :
    OrbitSafe β σ 2 ↔ Function.Injective σ := by
  rw [six_projection]
  constructor
  · intro h x y e
    by_contra a
    obtain ⟨z,w,_⟩ := six_all_slopes β p (x-y) 0 (sub_ne_zero.mpr a)
    exact h z (by rw [w,map_sub,e,sub_self])
  intro h x u
  exact six_nonzero_slope x (h (u.trans σ.map_zero.symm))

theorem six_full_width (p : 3≤s) :
    (∃ σ : K →ₗ[Trice] Signal (2*s), OrbitSafe β σ 2) ∧
    ∀ t, ∀ σ : K →ₗ[Trice] Signal t, OrbitSafe β σ 2 → 2*s≤t := by
  refine ⟨⟨β.toLinearMap,(six_safe_iff β p _).mpr β.injective⟩,?_⟩
  intro t σ h
  have d := Fintype.card_le_of_injective σ ((six_safe_iff β p σ).mp h)
  rwa [orbit_field_size β,Fintype.card_fun,Fintype.card_fin,
      show Fintype.card Trice=3 from ZMod.card _,Nat.pow_le_pow_iff_right (by decide : 1<3)] at d

end FormalResearch.Discrete.Tight.Packed
