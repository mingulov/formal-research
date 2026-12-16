import FormalResearch.Discrete.FanPhaseDistinct

/-!
# A common occupancy price for both parts of the split
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {m : ℕ} [NeZero m] {B : ℕ → Prop}

theorem phase_grid_average (w : Law Bool) (S J : Finset I)
    (ne : J.Nonempty) (g : w.p true ≤ γ)
    (gap : (S.card:ℝ)/m ≤ (γ-w.p true)*w.p true^(J.card-1))
    (nn : 0 ≤ h/P)
    (bound : ∀ k : ℕ, 1 ≤ k → B k →
      (h/P)^S.card*(γ^S.card)^k ≤ (m:ℝ)*(1/(m:ℝ))^k)
    (y : I → FiniteLetter m) :
    (h/P)^S.card * (iid (Fin m × Fin m) w).av (fun f => phaseGrid f S J B y) ≤
      (m:ℝ)*finiteRead (fun v : FiniteLetter m => v.1 = 0) Prod.snd (1/(m:ℝ)) J y := by
  by_cases b : B (phaseLabels J y)
  · simp only [phaseGrid,if_pos b]
    refine le_trans (mul_le_mul_of_nonneg_left (finite_grid_average w S J ne g gap y)
      (pow_nonneg nn _)) ?_
    unfold finiteRead
    split
    · exact bound _ (card_pos.mpr (ne.image _)) b
    rw [mul_zero,mul_zero]
  simp only [phaseGrid,if_neg b,Law.av_const,mul_zero]
  exact mul_nonneg (Nat.cast_nonneg _) (finite_read_nn _ _ (by positivity) J y)

theorem phase_charge_average (w : Law Bool) (q : Law (Fin 3)) (S J : Finset I)
    (ne : J.Nonempty) (g : w.p true ≤ γ)
    (gap : (S.card:ℝ)/m ≤ (γ-w.p true)*w.p true^(J.card-1))
    (nn : 0 ≤ h/P)
    (bound : ∀ k : ℕ, 1 ≤ k → B k →
      (h/P)^S.card*(γ^S.card)^k ≤ (m:ℝ)*(1/(m:ℝ))^k) :
    (iid (Fin m × Fin m) w).av (fun f => phaseCharge f q S J h P B) ≤
      (m:ℝ)*(q.p 0 * ((1+J.card:ℝ)/m))^J.card := by
  let G := fun v : FiniteLetter m => v.1 = 0
  have e : (finiteSplit m q).mass G = q.p 0 :=
    (finite_first m q (fun r => r = 0)).trans (q.mass_single 0)
  unfold phaseCharge phaseChance
  rw [Law.av_scale,Law.av_comm,← Law.av_scale]
  refine ((iid I (finiteSplit m q)).av_le
    (phase_grid_average w S J ne g gap nn bound)).trans ?_
  rw [Law.av_scale,← e,add_div]
  exact mul_le_mul_of_nonneg_left (finite_occupancy _ G Prod.snd (by positivity)
    (by intro W; rw [e,← Law.mass_single]; exact (finite_product q (fun r => r = 0) W).le)
    J le_rfl) (Nat.cast_nonneg _)

end FormalResearch.Discrete.Paths.Fan
