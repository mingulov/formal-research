import FormalResearch.Discrete.FanSoftOptimum

/-!
# A uniform comparison with the exponential expression

The defect of a binomial power below its exponential limit
shrinks at most quadratically on scaling the mean down.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


theorem soft_chord (ha : 0 ≤ a) (al : a ≤ 1) (x : ℝ) :
    exp (a*x) ≤ 1-a+a*exp x := by
  have t := mul_le_mul_of_nonneg_right (add_one_le_exp (-(a*x))) (exp_pos (a*x)).le
  have u := mul_le_mul_of_nonneg_right (add_one_le_exp (x-a*x)) (exp_pos (a*x)).le
  rw [← exp_add,neg_add_cancel,exp_zero] at t
  rw [← exp_add,sub_add_cancel] at u
  linarith only [mul_le_mul_of_nonneg_left t (sub_nonneg.mpr al),
    mul_le_mul_of_nonneg_left u ha]

theorem scalar_defect (ha : 0 ≤ a) (al : a ≤ 1) (n : 0 ≤ x) :
    a^2*(exp (-x)-(1-x)) ≤ exp (-(a*x))-(1-a*x) := by
  let g (t : ℝ) := exp (-(a*t))-(1-a*t)-a^2*(exp (-t)-(1-t))
  have d (t : ℝ) : HasDerivAt g (a*(1-a+a*exp (-t)-exp (-(a*t)))) t := by
    have q := hasDerivAt_id' t
    have b := q.const_mul a
    refine ((b.fun_neg.exp.fun_sub (b.const_sub 1)).fun_sub
      ((q.fun_neg.exp.fun_sub (q.const_sub 1)).const_mul (a^2))).congr_deriv ?_
    ring
  have mono : Monotone g := by
    apply monotone_of_deriv_nonneg (fun t => (d t).differentiableAt)
    intro t
    rw [(d t).deriv]
    apply mul_nonneg ha
    rw [sub_nonneg,← mul_neg]
    exact soft_chord ha al _
  have g₀ := mono n
  simp only [g,mul_zero,neg_zero,exp_zero] at g₀
  linarith only [g₀]

theorem powered_defect (ha : 0 ≤ a) (al : a ≤ 1) (n : 0 ≤ x)
    (u : x ≤ 1) (s : ℕ) :
    a^2*((exp (-x))^s-(1-x)^s) ≤ exp (-(a*x))^s-(1-a*x)^s := by
  have t := mul_le_of_le_one_left n al
  have k := sub_nonneg.mpr u
  have f : 0 ≤ exp (-x)-(1-x) := by linarith only [add_one_le_exp (-x)]
  rw [← geom_sum₂_mul,← geom_sum₂_mul (exp (-(a*x))) (1-a*x),mul_left_comm]
  apply mul_le_mul _ (scalar_defect ha al n) (by positivity)
  · exact sum_nonneg (fun i _ => mul_nonneg (pow_nonneg (exp_pos _).le _)
      (pow_nonneg (by linarith) _))
  apply sum_le_sum
  intro i _
  exact mul_le_mul (pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr (neg_le_neg t)) _)
    (pow_le_pow_left₀ k (sub_le_sub_left t 1) _) (pow_nonneg k _) (by positivity)

theorem power_poisson (ha : 0 ≤ a) (al : a ≤ 1) (n : 0 ≤ x)
    (u : x ≤ 1) (s : ℕ) (g : exp L - 1 ≤ exp L * a^2) :
    exp L*(1-a*x)^s - (exp L-1)*(1-x)^s ≤
      exp (L-s*(a*x)) - (exp L-1)*exp (-(s*x)) := by
  have z : 0 ≤ exp (-x)^s-(1-x)^s := sub_nonneg.mpr
    (pow_le_pow_left₀ (sub_nonneg.mpr u) (by linarith only [add_one_le_exp (-x)]) _)
  rw [sub_eq_add_neg L _,exp_add,← mul_neg (s:ℝ) (a*x),← mul_neg (s:ℝ) x,exp_nat_mul,exp_nat_mul]
  linarith only [mul_le_mul_of_nonneg_left (powered_defect ha al n u s) (exp_pos L).le,
    mul_le_mul_of_nonneg_right g z]

end FormalResearch.Discrete.Paths.Fan
