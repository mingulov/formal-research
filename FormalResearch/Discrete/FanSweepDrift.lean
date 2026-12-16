import FormalResearch.Discrete.FanSweepUniform

/-!
# The second scale hidden inside Q^e

Replacing Q^e by exp(-e/n²) is not relatively valid at cubic
starts. We retain the first correction to the exponent.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {N : ℕ → ℝ} {E : ℕ → ℕ} {x a b : ℝ}
variable {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, Nontrivial (V i)] {D K : ℕ → ℕ}

theorem sweep_log_second (l : Tendsto N atTop atTop) :
    Tendsto (fun i => N i * (N i^2 * (-log (widthQ (N i))) - 1)) atTop (𝓝 1) := by
  have f := (rung_fraction l).mul (rung_unit l).1
  rw [one_mul] at f
  have g := (rung_fraction l).inv₀ one_ne_zero
  rw [inv_one] at g
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' f g
  · filter_upwards [l.eventually_ge_atTop 2] with i n
    have h := log_le_sub_one_of_pos (width_log n).1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub
      (mul_le_mul_of_nonneg_left (show 1-widthQ (N i) ≤ -log (widthQ (N i)) by linarith only [h])
        (sq_nonneg _)) le_rfl) (show 0 ≤ N i by linarith))
    have p : 0 < N i := by linarith
    have q : 0 < N i-1 := by linarith
    rw [widthQ]
    exact le_of_eq (by field_simp; ring)
  filter_upwards [l.eventually_ge_atTop 2] with i n
  have h := one_sub_inv_le_log_of_pos (width_log n).1
  have p : 0 < N i := by linarith
  have q : 0 < N i-1 := by linarith
  refine (mul_le_mul_of_nonneg_left (sub_le_sub
    (mul_le_mul_of_nonneg_left (neg_le_neg h) (sq_nonneg _)) le_rfl) p.le).trans ?_
  rw [widthQ]
  exact le_of_eq (by field_simp; ring)

theorem sweep_power_drift (l : Tendsto N atTop atTop)
    (w : Tendsto (fun i => (E i:ℝ)/N i^3) atTop (𝓝 x)) :
    Tendsto (fun i => widthQ (N i)^E i / exp (-((E i:ℝ)/N i^2))) atTop (𝓝 (exp (-x))) := by
  have f := w.mul (sweep_log_second l)
  rw [mul_one] at f
  apply ((continuous_exp.tendsto _).comp f.neg).congr'
  filter_upwards [l.eventually_ge_atTop 2] with i n
  have p : 0 < N i := by linarith
  rw [Function.comp_apply,show -((E i:ℝ)/N i^3*(N i*(N i^2*(-log (widthQ (N i)))-1))) =
    E i*log (widthQ (N i)) - -((E i:ℝ)/N i^2) by field_simp; ring,
    exp_sub,exp_nat_mul,exp_log (width_log n).1]

end FormalResearch.Discrete.Paths.Fan
