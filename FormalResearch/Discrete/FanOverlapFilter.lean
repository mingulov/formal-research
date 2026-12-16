import FormalResearch.Discrete.FanOverlapBuild

/-!
# A common calculation for filtered column laws
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b t k n : ℕ} {P Q C K δ θ x m : ℝ}

def overlapFilter (q : Law V) (H : V → Prop) (y : V) :=
  if H y then (q.mass H)⁻¹ else 0

variable {H : V → Prop} {q : Law V}

theorem overlap_filter_nn (q : Law V) (H : V → Prop) (y : V) :
    0 ≤ overlapFilter q H y := by
  unfold overlapFilter
  split
  · exact inv_nonneg.mpr (q.mass_nonneg _)
  exact le_rfl

theorem overlap_filter_active {y : V} (h : 0 < overlapFilter q H y) : H y := by
  by_contra g
  simp [overlapFilter,g] at h

theorem overlap_filter_full (h : 0 < q.mass H) : q.av (overlapFilter q H) = 1 := by
  have e (y : V) : overlapFilter q H y = (q.mass H)⁻¹ * (if H y then 1 else 0) := by
    by_cases u : H y <;> simp [overlapFilter,u]
  rw [show overlapFilter q H = _ from funext e,Law.av_scale]
  exact inv_mul_cancel₀ h.ne'

omit [Fintype I] in
theorem overlap_filter_pay (n : ℕ) (hp : 0 < P) (a : 0 < θ) (l : θ ≤ 1)
    (h : θ*P^n ≤ (p 0).mass H) (i : I) (T : Scope 2 I) (z : Assignment 2 I V) :
    P^(if i ∈ T 0 then n else 0) *
      (brushPinned p T z 0 i).av (overlapFilter (p 0) H) ≤ θ⁻¹ := by
  have g := (mul_pos a (pow_pos hp n)).trans_le h
  by_cases t : i ∈ T 0
  · rw [if_pos t,brushPinned,if_pos t,brush_eval]
    unfold overlapFilter
    split
    · rw [← div_eq_mul_inv,div_le_iff₀ g,le_inv_mul_iff₀ a]
      exact h
    rw [mul_zero]
    exact (inv_pos.mpr a).le
  rw [if_neg t,pow_zero,one_mul,brushPinned,if_neg t,overlap_filter_full g]
  exact (one_le_inv₀ a).2 l

theorem overlap_product_avg (q r : Law V) (f g : V → ℝ) :
    q.av (fun y => r.av (fun z => f y * g z)) = q.av f * r.av g := by
  simp only [Law.av_scale]
  simp only [Law.av,sum_mul,mul_assoc]

omit [Fintype I] in
theorem overlap_pair_pay {f g : V → ℝ} (p : Fin 2 → Law V) (T : Scope 2 I)
    (z : Assignment 2 I V) (hp : 0 < P) (l : 0 < θ)
    (u : P^(if i ∈ T 0 then U.card else 0) * (brushPinned p T z 0 i).av f ≤ θ⁻¹)
    (v : P^(if j ∈ T 0 then W.card else 0) * (brushPinned p T z 0 j).av g ≤ θ⁻¹)
    (n : ∀ y, 0 ≤ g y) :
    P^((if i ∈ T 0 then U.card else 0) + (if j ∈ T 0 then W.card else 0)) *
      (brushPinned p T z 0 i).av (fun y => (brushPinned p T z 0 j).av
        (fun w => f y * g w)) ≤ (θ⁻¹)^2 := by
  rw [overlap_product_avg,pow_add,mul_mul_mul_comm,sq]
  exact mul_le_mul u v (mul_nonneg (by positivity) (av_nn _ n)) (by positivity)

end FormalResearch.Discrete.Paths.Fan
