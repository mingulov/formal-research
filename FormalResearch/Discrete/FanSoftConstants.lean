import FormalResearch.Discrete.FanPoissonGap

/-!
# Four elementary exponential comparisons

Each comparison uses the explicit remainder estimate for a
finite Taylor polynomial. The margin in the final bound is strict.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


theorem soft_exp_jump : exp (-(4/5:ℝ)) ≤ 9/20 := by
  have t := (abs_le.mp (Real.exp_bound (x:=-(4/5:ℝ)) (by norm_num)
    (show 0 < 7 by norm_num))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at t
  linarith only [t]

theorem soft_exp_first : exp (5/64:ℝ) ≤ 1082/1000 := by
  have t := (abs_le.mp (Real.exp_bound (x:=(5/64:ℝ)) (by norm_num)
    (show 0 < 4 by norm_num))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at t
  linarith only [t]

theorem soft_exp_second : exp (-(1/4:ℝ)) ≤ 779/1000 := by
  have t := (abs_le.mp (Real.exp_bound (x:=-(1/4:ℝ)) (by norm_num)
    (show 0 < 6 by norm_num))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at t
  linarith only [t]

theorem soft_exp_third : 939/1000 ≤ exp (-(1/16:ℝ)) := by
  have t := (abs_le.mp (Real.exp_bound (x:=-(1/16:ℝ)) (by norm_num)
    (show 0 < 5 by norm_num))).1
  norm_num [Finset.sum_range_succ,Nat.factorial] at t
  linarith only [t]

theorem soft_exp_margin (p : 0 < L) (q : L ≤ 1/4) :
    L < 2*(1-(exp (5*L/16) - (exp L-1)*exp (-(5*L/4)))) := by
  have h : 0 ≤ 4*L := by positivity
  have u : 4*L ≤ 1 := by linarith
  have a : exp (5*L/16) ≤ 1-4*L+(4*L)*(1082/1000) := by
    rw [show 5*L/16 = 4*L*(5/64) by ring]
    exact (soft_chord h u _).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left soft_exp_first h) _)
  have b : exp (-L) ≤ 1-4*L+(4*L)*(779/1000) := by
    rw [show -L = 4*L*(-(1/4)) by ring]
    exact (soft_chord h u _).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left soft_exp_second h) _)
  have c := soft_exp_third.trans (exp_le_exp.mpr (by linarith : -(1/16:ℝ) ≤ -(L/4)))
  have d := mul_le_mul c (sub_le_sub_left b 1)
    (by linarith : 0 ≤ 1-(1-4*L+(4*L)*(779/1000))) (exp_pos _).le
  have e : (exp L-1)*exp (-(5*L/4)) = exp (-(L/4))*(1-exp (-L)) := by
    rw [sub_mul,one_mul,← exp_add,mul_sub,mul_one,← exp_add]
    ring_nf
  rw [e]
  linarith only [a,d,p]

end FormalResearch.Discrete.Paths.Fan
