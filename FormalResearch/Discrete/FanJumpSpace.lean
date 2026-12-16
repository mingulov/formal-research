import FormalResearch.Discrete.FanJumpMesh

/-!
# A geometric buffer absorbs the finite-cell error

There is no polynomial lower bound on the slack between the
actual alphabet and the comparison exponent. Any fixed
strict difference in exponents suffices.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {s q : ℝ} {n : ℕ → ℝ}

theorem jump_space (p : ∀ d, 0 < n d) (v : ∀ a < s, ∀ᶠ d in atTop, a < log (n d)/(d:ℝ))
    (x : 0 < q) (l : q < 1) (m : exp (-s) < q) (C h : ℕ) :
    (∀ᶠ d in atTop, ((q⁻¹)^d+2)*(C:ℝ)^2 ≤ n d) ∧
    Tendsto (fun d => 1-((d+h:ℕ):ℝ)*(((q⁻¹)^d+2)*C/n d)) atTop (𝓝 1) := by
  have b : log q⁻¹ < s := by
    rw [log_inv]
    linarith only [(lt_log_iff_exp_lt x).mpr m]
  obtain ⟨r,a,w⟩ := exists_between b
  let z := q⁻¹/exp r
  have g : 0 < z := div_pos (inv_pos.mpr x) (exp_pos _)
  have f : z < 1 := (div_lt_one (exp_pos _)).mpr ((log_lt_iff_lt_exp (inv_pos.mpr x)).mp a)
  have e : ∀ᶠ d in atTop, ((q⁻¹)^d+2)/n d ≤ 3*z^d := by
    filter_upwards [v r w,eventually_gt_atTop 0] with d t y
    have j : exp r ^ d ≤ n d := by
      rw [← exp_nat_mul,← log_le_log_iff (exp_pos _) (p d),log_exp,mul_comm]
      exact ((lt_div_iff₀ (by positivity)).mp t).le
    have k : 1 ≤ (q⁻¹)^d := one_le_pow₀ ((one_le_inv₀ x).mpr l.le)
    unfold z
    rw [div_pow,← mul_div_assoc]
    exact div_le_div₀ (by positivity) (by linarith only [k]) (by positivity) j
  have u := tendsto_pow_atTop_nhds_zero_of_lt_one g.le f
  constructor
  · have t := u.const_mul (3*(C:ℝ)^2)
    rw [mul_zero] at t
    filter_upwards [e,t.eventually_lt_const zero_lt_one] with d r' y
    rw [← div_le_one (p d)]
    have A := mul_le_mul_of_nonneg_right r' (sq_nonneg (C:ℝ))
    rw [div_mul_eq_mul_div] at A
    linarith only [A,y]
  have t := ((tendsto_self_mul_const_pow_of_lt_one g.le f).add (u.const_mul (h:ℝ))).const_mul
    (3*(C:ℝ))
  rw [mul_zero,add_zero,mul_zero] at t
  have o : Tendsto (fun d => ((d+h:ℕ):ℝ)*(((q⁻¹)^d+2)*C/n d)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t ?_ ?_
    · exact Eventually.of_forall fun d => by have := p d; positivity
    filter_upwards [e] with d r'
    rw [Nat.cast_add]
    have A := mul_le_mul_of_nonneg_left r' (show 0 ≤ ((d:ℝ)+h)*C by positivity)
    rw [mul_assoc,← mul_div_assoc (C:ℝ),mul_comm (C:ℝ) (_ + _)] at A
    linarith only [A]
  simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub o

end FormalResearch.Discrete.Paths.Fan
