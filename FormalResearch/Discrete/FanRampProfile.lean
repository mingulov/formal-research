import FormalResearch.Discrete.FanRampLower

/-!
# The complete fixed-gap profile at arbitrary widths

The reciprocal normalized price is asymptotically the sum of
the sharp clipping retention and the exponential obstruction,
in relative error. No comparison of these scales is assumed.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {s : ℝ} {d h : ℕ}

def rampWindow (B : ℝ) (d h : ℕ) := h * (log B / d) - log (loss (d+h))

theorem ramp_identity (hd : 2 ≤ d) (B : ℝ) (h : ℕ) (x : ℝ) :
    x / loss (d+h) * (1+exp (-rampWindow B d h)) = x * rampScale B d h := by
  have g := zero_lt_one.trans_le (loss_ge (hd.trans (Nat.le_add_right d h)))
  rw [rampWindow,neg_sub,sub_eq_add_neg,exp_add,exp_log g,rampScale,rootWidth,
    ← exp_nat_mul,mul_neg,mul_add,mul_one,mul_add,← mul_assoc,div_mul_cancel₀ _ g.ne',
    div_eq_mul_inv,loss,inv_inv]

variable (X : ℕ → Type) [∀ i, Fintype (X i)] [∀ i, Nontrivial (X i)]
variable {D : ℕ → ℕ}

theorem ramp_profile (a : Tendsto D atTop atTop) (h : ℕ) :
    Tendsto (fun i => peakRatio (X i) (D i) (D i+h) *
      rampScale (Fintype.card (X i)) (D i) h) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro x l
    have g : max 0 x < 1 := max_lt zero_lt_one l
    filter_upwards [a.eventually_ge_atTop 2,a.eventually (ramp_free h (le_max_left 0 x) g)]
      with i hd f
    exact (le_max_right _ x).trans_lt ((div_lt_iff₀ (ramp_scale_pos hd _ _)).mp
      (jump_below_peak (f (X i))))
  intro y u
  exact (a.eventually (ramp_peak_upper h u)).mono fun i t => t (X i)

theorem ramp_relative (a : Tendsto D atTop atTop) (h : ℕ) :
    Tendsto (fun i => peakRatio (X i) (D i) (D i+h) / loss (D i+h) *
      (1+exp (-rampWindow (Fintype.card (X i)) (D i) h))) atTop (𝓝 1) := by
  apply (ramp_profile X a h).congr'
  filter_upwards [a.eventually_ge_atTop 2] with i hd
  exact (ramp_identity hd _ _ _).symm

theorem ramp_logistic (a : Tendsto D atTop atTop)
    (w : Tendsto (fun i => rampWindow (Fintype.card (X i)) (D i) h) atTop (𝓝 s)) :
    Tendsto (fun i => peakRatio (X i) (D i) (D i+h)/loss (D i+h)) atTop
      (𝓝 (1/(1+exp (-s)))) := by
  have g := ((continuous_exp.tendsto _).comp w.neg).const_add 1
  apply ((ramp_relative X a h).div g (by positivity)).congr
  intro i
  exact mul_div_cancel_right₀ _ (by positivity)

end FormalResearch.Discrete.Paths.Fan
