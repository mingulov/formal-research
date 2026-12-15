import FormalResearch.Discrete.FanJumpSharp

/-!
# Logarithmic upper bound for comparison at exponential widths

Keep the term from the universal clipping price explicit. It
vanishes on the logarithmic scale per starting degree.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d k h : ℕ} {V : Type} [Fintype V] [Nontrivial V] {s : ℝ}

theorem jump_log_upper (V : Type) [Fintype V] [Nontrivial V] (hd : 2 ≤ d) (h : ℕ) :
    peakRatio V d (d+h) ≤
      exp (h * (log (Fintype.card V)/(d:ℝ) + log (loss (d+h))/(d+h:ℕ))) := by
  let n := (Fintype.card V:ℝ)
  let A := peakRatio V d (d+h)
  have x : 1 < n := by unfold n; exact_mod_cast Fintype.one_lt_card (α:=V)
  have v := zero_lt_one.trans x
  have z : 0 < (d:ℝ) := by positivity
  have g : 0 < ((d+h:ℕ):ℝ) := by positivity
  obtain ⟨a,_,m⟩ := peak_upper V hd (Nat.le_add_right d h)
  have b : 0 < A := zero_lt_one.trans_le a
  have y := zero_lt_one.trans_le (loss_ge (show 2 ≤ d+h by omega))
  have w := Real.log_le_log (pow_pos b _) m
  rw [Nat.add_sub_cancel_left,log_pow,log_pow,log_mul v.ne' y.ne'] at w
  rw [← log_le_log_iff b (exp_pos _),log_exp]
  have u : log A ≤ h*((log n + log (loss (d+h)))/((d+h:ℕ):ℝ)) := by
    rw [← mul_div_assoc,le_div_iff₀ g,mul_comm (log A)]
    exact w
  rw [add_div] at u
  refine u.trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (Nat.cast_nonneg _))
  exact div_le_div_of_nonneg_left (log_pos x).le z
    (by exact_mod_cast Nat.le_add_right d h)

theorem jump_log_small :
    Tendsto (fun k : ℕ => log (loss k)/(k:ℝ)) atTop (𝓝 0) := by
  have g : Tendsto (fun k : ℕ => log k / k) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have m := log_loss.mul g
  rw [one_mul] at m
  apply m.congr'
  filter_upwards [eventually_gt_atTop 1] with k v
  have b := log_pos (show (1:ℝ) < k by exact_mod_cast v)
  exact div_mul_div_cancel₀ b.ne'

theorem peak_upper_limit {X : ℕ → Type} [∀ d, Fintype (X d)] [∀ d, Nontrivial (X d)]
    (a : Tendsto (fun d => log (Fintype.card (X d))/(d:ℝ)) atTop (𝓝 s))
    (h : ℕ) {y : ℝ} (u : exp (h*s) < y) :
    ∀ᶠ d in atTop, peakRatio (X d) d (d+h) < y := by
  have m := a.add (jump_log_small.comp (tendsto_add_atTop_nat h))
  rw [add_zero] at m
  have g := (continuous_exp.tendsto _).comp (m.const_mul (h:ℝ))
  filter_upwards [eventually_ge_atTop 2,g.eventually_lt_const u] with d hd l
  exact (jump_log_upper (X d) hd h).trans_lt l

end FormalResearch.Discrete.Paths.Fan
