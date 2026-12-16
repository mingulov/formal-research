import FormalResearch.Discrete.FanSweepTest

/-!
# The two normalizations of the gap

Parameter a=n² log n/e. A bounded a gives the scaled cap max(1,a).
If a diverges then the complementary exponential itself dominates
the one-step floor, including when log n/e vanishes.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {N : ℕ → ℝ} {E : ℕ → ℕ} {x a b : ℝ}
variable {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, Nontrivial (V i)] {D K : ℕ → ℕ}

theorem sweep_rate_scale (l : Tendsto N atTop atTop)
    (w : Tendsto (fun i => sweepScale (N i) (E i)) atTop (𝓝 x)) :
    Tendsto (fun i => sweepRate (N i) (E i)) atTop (𝓝 0) := by
  apply (w.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp l)).congr'
  filter_upwards [l.eventually_gt_atTop 0] with i n
  rw [Function.comp_apply,sweepScale,mul_div_cancel_left₀ _ (by positivity)]

theorem sweep_cap_limit (l : Tendsto N atTop atTop) (g : ∀ᶠ i in atTop, 0 < E i)
    (w : Tendsto (fun i => sweepScale (N i) (E i)) atTop (𝓝 x)) :
    Tendsto (fun i => N i^2*sweepCap (N i) (E i)) atTop (𝓝 x) ∧
    Tendsto (fun i => N i^2*sweepUnit (N i) (E i)) atTop (𝓝 (max 1 x)) := by
  have t := (continuous_exp.tendsto _).comp (sweep_rate_scale l w).neg
  rw [neg_zero,exp_zero] at t
  have f : Tendsto (fun i => sweepCap (N i) (E i)/sweepRate (N i) (E i)) atTop
      (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' t tendsto_const_nhds
    · filter_upwards [l.eventually_ge_atTop 2,g] with i n p
      exact (gap_sandwich (sweep_pos n p).1).1
    filter_upwards [l.eventually_ge_atTop 2,g] with i n p
    exact (gap_sandwich (sweep_pos n p).1).2
  have h := w.mul f
  rw [mul_one] at h
  have b : Tendsto (fun i => N i^2*sweepCap (N i) (E i)) atTop (𝓝 x) := by
    apply h.congr'
    filter_upwards [l.eventually_ge_atTop 2,g] with i n p
    rw [sweepScale,mul_assoc,mul_div_cancel₀ _ (sweep_pos n p).1.ne']
  refine ⟨b,((tendsto_const_nhds (x:=(1:ℝ))).max b).congr' ?_⟩
  filter_upwards [l.eventually_gt_atTop 0] with i n
  rw [sweepUnit,mul_max_of_nonneg _ _ (sq_nonneg _),mul_div_cancel₀ _ (by positivity)]

theorem sweep_cap_large (l : Tendsto N atTop atTop) (g : ∀ᶠ i in atTop, 0 < E i)
    (w : Tendsto (fun i => sweepScale (N i) (E i)) atTop atTop) :
    ∀ᶠ i in atTop, sweepUnit (N i) (E i) = sweepCap (N i) (E i) := by
  filter_upwards [l.eventually_ge_atTop 2,g,w.eventually_ge_atTop 2] with i n p a
  have r := (sweep_pos n p).1
  apply max_eq_right
  rw [sweepCap,le_sub_comm,exp_neg,← one_div]
  have m : 1+(sweepRate (N i) (E i)) ≤ exp (sweepRate (N i) (E i)) := by
    rw [add_comm]
    exact add_one_le_exp _
  have j : 0 < N i := by linarith
  refine (one_div_le_one_div_of_le (by positivity) m).trans ?_
  rw [sweepScale] at a
  field_simp
  linarith only [a,mul_le_mul_of_nonneg_right (show 4 ≤ (N i)^2 by nlinarith) r.le]

theorem sweep_complement (p : 0 < a) (b : a ≤ 1) (v : 0 < x) :
    a*(1-exp (-x)) ≤ 1-exp (-(a*x)) := by
  have h := complement_exp (mul_le_of_le_one_left v.le b)
    (show x ≤ a*x + (1/a-1)*(a*x) by field_simp; linarith)
    (sub_nonneg.mpr ((one_le_div p).mpr b))
  rw [← add_sub_assoc,add_comm (1:ℝ),add_sub_cancel_right,one_div,inv_mul_eq_div] at h
  rw [mul_comm]
  exact (le_div_iff₀ p).mp h.2

end FormalResearch.Discrete.Paths.Fan
