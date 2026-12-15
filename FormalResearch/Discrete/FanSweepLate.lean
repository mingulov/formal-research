import FormalResearch.Discrete.FanSweepLarge

/-!
# Consequences of a bounded gap scale

For n² log n/e bounded, e grows faster than n². In particular
the one-step comparison is eventually untruncated.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {N : ℕ → ℝ} {E : ℕ → ℕ} {x a b : ℝ}
variable {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, Nontrivial (V i)] {D K : ℕ → ℕ}

theorem sweep_late (l : Tendsto N atTop atTop) (g : ∀ᶠ i in atTop, 0 < E i)
    (w : Tendsto (fun i => sweepScale (N i) (E i)) atTop (𝓝 x)) :
    Tendsto (fun i => (E i:ℝ)/N i^2) atTop atTop ∧
      (∀ᶠ i in atTop, 2 ≤ E i) ∧
      Tendsto (fun i => widthQ (N i)^E i) atTop (𝓝 0) ∧
      Tendsto (fun i => widthQ (N i)^(E i-1)) atTop (𝓝 0) := by
  have h : 0 < |x|+1 := by positivity
  have a : Tendsto (fun i => (E i:ℝ)/N i^2) atTop atTop := by
    have t := (tendsto_log_atTop.comp l).atTop_div_const h
    refine tendsto_atTop_mono' _ ?_ t
    filter_upwards [l.eventually_gt_atTop 1,g,w.eventually_lt_const
      (show x < |x|+1 by linarith [le_abs_self x])] with i n e u
    have p := zero_lt_one.trans n
    rw [Function.comp_apply,div_le_div_iff₀ h (by positivity)]
    rw [sweepScale,sweepRate,← mul_div_assoc,div_lt_iff₀ (by positivity)] at u
    linarith only [u]
  have m : ∀ᶠ i in atTop, 2 ≤ E i := by
    filter_upwards [a.eventually_ge_atTop 2,l.eventually_ge_atTop 2] with i t n
    have p : 0 < N i := by linarith
    rw [le_div_iff₀ (by positivity)] at t
    exact_mod_cast (show (2:ℝ) ≤ ↑(E i) by nlinarith)
  have b : Tendsto (fun i => widthQ (N i)^E i) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp a))
    · filter_upwards [l.eventually_ge_atTop 2] with i n
      exact (pow_pos (width_log n).1 _).le
    filter_upwards [l.eventually_ge_atTop 2,g] with i n e
    exact (step_power_compare n e).2.1
  have f := b.div (rung_unit l).2 one_ne_zero
  rw [zero_div] at f
  refine ⟨a,m,b,f.congr' ?_⟩
  filter_upwards [l.eventually_ge_atTop 2,g] with i n e
  rw [Pi.div_apply,div_eq_iff (width_log n).1.ne',← pow_succ,Nat.sub_add_cancel e]

theorem sweep_reciprocal (p : 0 < x)
    (w : Tendsto (fun i => sweepScale (N i) (E i)) atTop (𝓝 x)) :
    Tendsto (fun i => (E i:ℝ)/(N i^2*log (N i))) atTop (𝓝 (1/x)) := by
  apply ((tendsto_const_nhds (x:=(1:ℝ))).div w p.ne').congr
  intro i
  rw [Pi.div_apply,sweepScale,sweepRate,← mul_div_assoc,one_div,inv_div]

end FormalResearch.Discrete.Paths.Fan
