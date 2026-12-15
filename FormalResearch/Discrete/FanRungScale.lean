import FormalResearch.Discrete.FanRungSeven

/-!
# Two scales on the uniform hole table

A bounded number of additional leaves has cost j/n² before the
row load decays. Above the threshold, even the scaled excess goes
to zero.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {N : ℕ → ℝ} {D K E : ℕ → ℕ} {x y : ℝ} {j : ℕ}

theorem rung_fraction (l : Tendsto N atTop atTop) :
    Tendsto (fun i => (N i-1)/N i) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop l)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [l.eventually_gt_atTop 0] with i g
  rw [sub_div,div_self g.ne']

theorem rung_unit (l : Tendsto N atTop atTop) :
    Tendsto (fun i => N i^2 * (1-widthQ (N i))) atTop (𝓝 1) ∧
      Tendsto (fun i => widthQ (N i)) atTop (𝓝 1) := by
  have t : Tendsto (fun i => N i^2 * (1-widthQ (N i))) atTop (𝓝 1) := by
    have f := (slice_decay_scale l zero_lt_one (rung_fraction l)).1
    rw [div_one] at f
    exact f
  have a := (tendsto_const_nhds (x:=(1:ℝ))).sub
    (t.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp l))
  rw [sub_zero] at a
  refine ⟨t,a.congr' ?_⟩
  filter_upwards [l.eventually_gt_atTop 0] with i p
  rw [Function.comp_apply,mul_div_cancel_left₀ _ (by positivity),sub_sub_cancel]

theorem rung_units (l : Tendsto N atTop atTop) (j : ℕ) :
    Tendsto (fun i => N i^2 * (1-widthQ (N i)^j)) atTop (𝓝 (j:ℝ)) := by
  obtain ⟨v,a⟩ := rung_unit l
  have g := v.const_mul (j:ℝ)
  rw [mul_one] at g
  have b := g.mul ((tendsto_const_nhds (x:=(1:ℝ))).sub
    (((tendsto_const_nhds (x:=(1:ℝ))).sub a).const_mul (j:ℝ)))
  rw [sub_self,mul_zero,sub_zero,mul_one] at b
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' b g
  · filter_upwards [l.eventually_ge_atTop 1] with i p
    obtain ⟨q,u,_⟩ := width_range p
    have z := mul_le_mul_of_nonneg_left (at_least_one_trial j q u.le).1 (sq_nonneg (N i))
    linarith only [z]
  filter_upwards [l.eventually_ge_atTop 1] with i p
  obtain ⟨q,u,_⟩ := width_range p
  have z := mul_le_mul_of_nonneg_left (at_least_one_trial j q u.le).2 (sq_nonneg (N i))
  linarith only [z]

theorem rung_below (l : Tendsto N atTop atTop) (p : 0 < x) (r : x < 1)
    (u : Tendsto (fun i => (E i:ℝ)/(N i^2*log (N i))) atTop (𝓝 x)) :
    Tendsto (fun i => widthQ (N i)^E i) atTop (𝓝 0) ∧
    Tendsto (fun i => tailLoad (N i) (E i)) atTop atTop := by
  have f := rung_fraction l
  obtain ⟨a,b⟩ := slice_power_load l p r f u
  refine ⟨a,(f.pos_mul_atTop zero_lt_one b).congr' ?_⟩
  filter_upwards [l.eventually_gt_atTop 0] with i t
  change (N i-1)/N i*(N i*widthQ (N i)^E i) = (N i-1)*widthQ (N i)^E i
  rw [← mul_assoc,div_mul_cancel₀ _ t.ne']

theorem rung_above (l : Tendsto N atTop atTop) (r : 1 < x)
    (u : Tendsto (fun i => (E i:ℝ)/(N i^2*log (N i))) atTop (𝓝 x)) :
    Tendsto (fun i => tailLoad (N i) (E i)) atTop (𝓝 0) := by
  have f := rung_fraction l
  have v : Tendsto (fun i => E i * (-log (widthQ (N i)))/log (N i))
      atTop (𝓝 x) := by
    have z := slice_log_load l zero_lt_one f u
    rw [div_one] at z
    exact z
  have b := (v.sub_const 1).pos_mul_atTop (sub_pos.mpr r) (tendsto_log_atTop.comp l)
  have a : Tendsto (fun i => N i*widthQ (N i)^E i) atTop (𝓝 0) := by
    apply (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp b)).congr'
    filter_upwards [l.eventually_ge_atTop 2] with i n
    have h : 1 < N i := by linarith
    simp only [Function.comp_apply,sub_mul,one_mul,div_mul_cancel₀ _ (log_pos h).ne',
      mul_neg,neg_sub,sub_neg_eq_add,exp_add,exp_log (zero_lt_one.trans h),
      exp_nat_mul,exp_log (width_log n).1]
  have h := f.mul a
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [l.eventually_gt_atTop 0] with i t
  rw [← mul_assoc,div_mul_cancel₀ _ t.ne']
  rfl

end FormalResearch.Discrete.Paths.Fan
