import FormalResearch.Discrete.FanStepExact

/-!
# A uniform relative estimate for the vanishing numerator

The two decay scales differ by at most 2/n in relative terms.
Taking the complementary exponential preserves the same bound,
even if the exponent is only 1/n².
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {x a b u : ℝ} {k : ℕ}

theorem complement_exp (l : a ≤ b) (h : b ≤ a + u*a) (w : 0 ≤ u) :
    exp (-b) ≤ exp (-a) ∧ 1-exp (-b) ≤ (1+u)*(1-exp (-a)) := by
  refine ⟨exp_le_exp.mpr (neg_le_neg l),?_⟩
  have t := mul_le_mul_of_nonneg_left (add_one_le_exp (a-b)) (exp_pos (-a)).le
  rw [← exp_add,show -a + (a-b) = -b by ring] at t
  have z := mul_le_mul_of_nonneg_left (add_one_le_exp a) (exp_pos (-a)).le
  rw [← exp_add,neg_add_cancel,exp_zero] at z
  linarith only [t,mul_le_mul_of_nonneg_left h (exp_pos (-a)).le,mul_le_mul_of_nonneg_left z w]

theorem step_power_compare (v : 2 ≤ x) (t : 0 < k) :
    let a := (k:ℝ)/x^2
    let r := widthQ x^k
    let u := exp (-a)
    0 < r ∧ r ≤ u ∧ u < 1 ∧ 1-r ≤ (1+2/x)*(1-u) ∧ u-r ≤ 2/x := by
  intro a r u
  have n : 0 < x := by linarith
  have q := (width_log v).1
  obtain ⟨c,f⟩ := width_log_error v k
  let b := k*(-log (widthQ x))
  have g : exp (-b) = r := by
    unfold b r
    rw [mul_neg,neg_neg,exp_nat_mul,exp_log q]
  have s : 0 < a := by unfold a; positivity
  have w : 0 ≤ 2/x := by positivity
  obtain ⟨l,h⟩ := complement_exp (show a ≤ b from sub_nonneg.mp c)
    (show b ≤ a + (2/x)*a by
      change b-a ≤ 2*a/x at f
      rw [div_mul_eq_mul_div]
      linarith only [f]) w
  rw [g] at l h
  have up : 0 < u := exp_pos _
  exact ⟨pow_pos q _,l,exp_lt_one_iff.mpr (neg_neg_of_pos s),h,
    by change 1-r ≤ (1+2/x)*(1-u) at h; linarith only [h,mul_nonneg w up.le]⟩

theorem relative_fractions (ap : 0 < a) (bp : 0 < b)
    {r v : ℝ} (rn : 0 < r) (s : r ≤ u) (l : u < 1)
    (h : 1-r ≤ (1+v)*(1-u)) (w : u-r ≤ v) (z : 0 ≤ v) :
    let ratio := ((1-r)/(a⁻¹+r)) / ((1-u)/(b+u))
    min 1 (a*b) ≤ ratio ∧ ratio ≤ (1+v)*(1+|a*b-1|+a*v) := by
  intro ratio
  have g := sub_pos.mpr l
  have un := rn.trans_le s
  have f : 0 < a⁻¹+r := by positivity
  have e : ratio = ((1-r)/(1-u))*((b+u)/(a⁻¹+r)) := by
    unfold ratio
    field_simp
  have c : min 1 (a*b) ≤ (b+u)/(a⁻¹+r) := by
    rw [le_div_iff₀ f,mul_add]
    refine add_le_add ?_ ((mul_le_of_le_one_left rn.le (min_le_left _ _)).trans s)
    rw [← div_eq_mul_inv,div_le_iff₀ ap,mul_comm b]
    exact min_le_right _ _
  have j : (b+u)/(a⁻¹+r) ≤ 1+|a*b-1|+a*v := by
    rw [div_le_iff₀ f]
    have m := (le_abs_self (a*b-1))
    have y := mul_nonneg (abs_nonneg (a*b-1)) rn.le
    have d := mul_nonneg (mul_nonneg ap.le z) rn.le
    rw [add_mul _ (a*v),add_mul (1:ℝ),one_mul,mul_add,mul_add (a*v),
      mul_assoc a v,mul_left_comm a v,mul_inv_cancel₀ ap.ne',mul_one]
    rw [← div_eq_mul_inv]
    have k : b ≤ a⁻¹ + |a*b-1|/a := by
      rw [← one_div,← add_div,le_div_iff₀ ap]
      linarith only [m]
    linarith only [y,d,w,k]
  rw [e]
  exact ⟨c.trans (le_mul_of_one_le_left (by positivity) ((one_le_div g).mpr (by linarith))),
    mul_le_mul ((div_le_iff₀ g).mpr h) j (by positivity) (by positivity)⟩

end FormalResearch.Discrete.Paths.Fan
