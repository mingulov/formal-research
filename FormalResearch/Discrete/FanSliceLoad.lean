import FormalResearch.Discrete.FanSliceScale

/-!
# Power loads between the two clipping thresholds

Intermediate logarithmic exponents make the low term small in
absolute mass but large compared to the surviving high term.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {N B Q : ℕ → ℝ} {D K E : ℕ → ℕ} {x y a b n : ℝ}

theorem slice_power_band (l : Tendsto N atTop atTop) (p : 0 < x) (r : x < 1)
    (t : ∀ᶠ i in atTop, 0 < Q i)
    (v : Tendsto (fun i => E i * (-log (Q i))/log (N i)) atTop (𝓝 x)) :
    Tendsto (fun i => Q i ^ E i) atTop (𝓝 0) ∧
      Tendsto (fun i => N i * Q i ^ E i) atTop atTop := by
  have g := tendsto_log_atTop.comp l
  have f := v.pos_mul_atTop p g
  have b := ((tendsto_const_nhds (x:=(1:ℝ))).sub v).pos_mul_atTop (sub_pos.mpr r) g
  constructor
  · apply (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp f)).congr'
    filter_upwards [l.eventually_gt_atTop 1,t] with i n a
    simp only [Function.comp_apply,div_mul_cancel₀ _ (log_pos n).ne',mul_neg,neg_neg,
      exp_nat_mul,exp_log a]
  apply (tendsto_exp_atTop.comp b).congr'
  filter_upwards [l.eventually_gt_atTop 1,t] with i n a
  simp only [Function.comp_apply,sub_mul,one_mul,div_mul_cancel₀ _ (log_pos n).ne',
    mul_neg,sub_neg_eq_add,exp_add,exp_log (zero_lt_one.trans n),exp_nat_mul,exp_log a]

theorem slice_power_load (l : Tendsto N atTop atTop) (p : 0 < x) (r : x < b)
    (w : Tendsto (fun i => B i/N i) atTop (𝓝 b))
    (u : Tendsto (fun i => (E i:ℝ)/(N i^2*log (N i))) atTop (𝓝 x)) :
    Tendsto (fun i => sliceQ (N i) (B i) ^ E i) atTop (𝓝 0) ∧
    Tendsto (fun i => N i * sliceQ (N i) (B i) ^ E i) atTop atTop := by
  have z := p.trans r
  apply slice_power_band l (div_pos p z) ((div_lt_one z).mpr r) _ (slice_log_load l z w u)
  filter_upwards [l.eventually_gt_atTop 0,(tendsto_order.mp w).1 _ z] with i n t
  have c := (div_pos_iff_of_pos_right n).mp t
  unfold sliceQ
  positivity

end FormalResearch.Discrete.Paths.Fan
