import FormalResearch.Discrete.FanRampProfile

/-!
# Both ends of the relative profile

The full universal price is approached if and only if the
logarithmic window diverges to the right. To the left the
exponential estimate is relatively exact.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {s : ℝ} {D : ℕ → ℕ} {h : ℕ}
variable (X : ℕ → Type) [∀ i, Fintype (X i)] [∀ i, Nontrivial (X i)]

theorem ramp_logistic_iff (a : Tendsto D atTop atTop) :
    Tendsto (fun i => peakRatio (X i) (D i) (D i+h)/loss (D i+h)) atTop
      (𝓝 (1/(1+exp (-s)))) ↔
    Tendsto (fun i => rampWindow (Fintype.card (X i)) (D i) h) atTop (𝓝 s) := by
  refine ⟨fun g => ?_,ramp_logistic X a⟩
  have f := ((ramp_relative X a h).div g (by positivity)).sub_const 1
  rw [one_div,one_div,inv_inv,add_sub_cancel_left] at f
  have j := (f.log (exp_pos _).ne').neg
  rw [log_exp,neg_neg] at j
  apply j.congr'
  filter_upwards [a.eventually_ge_atTop 2] with i hd
  have m := zero_lt_one.trans_le (loss_ge (hd.trans (Nat.le_add_right _ h)))
  have l := zero_lt_one.trans_le (peak_upper (X i) hd (Nat.le_add_right _ h)).1
  rw [Pi.div_apply,mul_div_cancel_left₀ _ (div_pos l m).ne',add_sub_cancel_left,log_exp,neg_neg]

theorem ramp_saturated_iff (a : Tendsto D atTop atTop) :
    Tendsto (fun i => peakRatio (X i) (D i) (D i+h)/loss (D i+h)) atTop (𝓝 1) ↔
    Tendsto (fun i => rampWindow (Fintype.card (X i)) (D i) h) atTop atTop := by
  constructor
  · intro l
    apply tendsto_atTop.2
    intro x
    have r := l.mul_const (1+exp (-x))
    have y : 1 < 1*(1+exp (-x)) := by rw [one_mul]; exact lt_add_of_pos_right _ (exp_pos _)
    filter_upwards [a.eventually_ge_atTop 2,(ramp_relative X a h).eventually_lt r y]
      with i hd u
    have m := zero_lt_one.trans_le (loss_ge (hd.trans (Nat.le_add_right _ h)))
    have j := zero_lt_one.trans_le (peak_upper (X i) hd (Nat.le_add_right _ h)).1
    have v := lt_of_mul_lt_mul_left u (div_pos j m).le
    exact (neg_lt_neg_iff.mp (exp_lt_exp.mp (lt_of_add_lt_add_left v))).le
  intro l
  have m := (tendsto_exp_neg_atTop_nhds_zero.comp l).const_add 1
  rw [add_zero] at m
  have g := (ramp_relative X a h).div m one_ne_zero
  rw [div_one] at g
  exact g.congr fun i => mul_div_cancel_right₀ _ (by positivity)

theorem ramp_exponential_iff (a : Tendsto D atTop atTop) :
    Tendsto (fun i => peakRatio (X i) (D i) (D i+h) *
      rootWidth (Fintype.card (X i)) (D i) ^ h) atTop (𝓝 1) ↔
    Tendsto (fun i => rampWindow (Fintype.card (X i)) (D i) h) atTop atBot := by
  have m : Tendsto (fun i => peakRatio (X i) (D i) (D i+h) *
      rootWidth (Fintype.card (X i)) (D i) ^ h *
      (1+exp (rampWindow (Fintype.card (X i)) (D i) h))) atTop (𝓝 1) := by
    refine (ramp_profile X a h).congr' ?_
    filter_upwards [a.eventually_ge_atTop 2] with i hd
    have g := zero_lt_one.trans_le (loss_ge (hd.trans (Nat.le_add_right _ h)))
    rw [rampWindow,sub_eq_add_neg,exp_add,exp_neg,exp_log g,loss,inv_inv,rampScale,
      rootWidth,← exp_nat_mul,mul_neg,exp_neg]
    have z := exp_pos ((h:ℝ)*(log (Fintype.card (X i))/D i))
    field_simp
    ring
  constructor
  · intro l
    apply tendsto_atBot.2
    intro x
    have r := l.mul_const (1+exp x)
    have y : 1 < 1*(1+exp x) := by rw [one_mul]; exact lt_add_of_pos_right _ (exp_pos _)
    filter_upwards [a.eventually_ge_atTop 2,m.eventually_lt r y] with i hd u
    have j := zero_lt_one.trans_le (peak_upper (X i) hd (Nat.le_add_right _ h)).1
    have z : 0 < rootWidth (Fintype.card (X i)) (D i) := exp_pos _
    have v := lt_of_mul_lt_mul_left u (mul_pos j (pow_pos z h)).le
    exact (exp_lt_exp.mp (lt_of_add_lt_add_left v)).le
  intro l
  have t := (tendsto_exp_atBot.comp l).const_add 1
  rw [add_zero] at t
  have g := m.div t one_ne_zero
  rw [div_one] at g
  exact g.congr fun i => mul_div_cancel_right₀ _ (by positivity)

end FormalResearch.Discrete.Paths.Fan
