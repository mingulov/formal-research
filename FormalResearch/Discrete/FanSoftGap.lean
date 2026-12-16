import FormalResearch.Discrete.FanAtomMove

/-!
# Deletion and replacement inequalities for a soft threshold

Summing the loss on deleting one summand controls twice the
gain. Low atoms have a complementary response bound.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


def relief (L x : ℝ) := 1-payoff L x

theorem relief_zero (h : x ≤ L) : relief L x = 0 := by
  rw [relief,payoff,min_eq_left (one_le_exp_iff.mpr (sub_nonneg.mpr h)),sub_self]

theorem relief_high (h : L ≤ x) : relief L x = 1-exp (L-x) := by
  rw [relief,payoff,min_eq_right (exp_le_one_iff.mpr (sub_nonpos.mpr h))]

theorem soft_balance (h : 0 ≤ x) : 2*(1-exp (-x))-x ≤ exp (-x)*x := by
  let g (t : ℝ) := (t+2)*exp (-t)+t
  have d (t : ℝ) : HasDerivAt g (1-(t+1)*exp (-t)) t := by
    have q := hasDerivAt_id' t
    refine ((((q.add_const 2).mul q.fun_neg.exp).add q)).congr_deriv ?_
    ring
  have mono : Monotone g := by
    apply monotone_of_deriv_nonneg (fun t => (d t).differentiableAt)
    intro t
    rw [(d t).deriv,exp_neg,← div_eq_mul_inv,sub_nonneg,div_le_one (exp_pos t)]
    exact add_one_le_exp _
  have f := mono h
  simp only [g,neg_zero,exp_zero] at f
  linarith only [f]

theorem jump_low (h : 0 < L) (n : 0 ≤ x) (t : 0 ≤ a) (u : a ≤ L) :
    L*(relief L (x+a)-relief L x) ≤ a*min x L := by
  rcases le_total x L with p|p
  · rw [relief_zero p,min_eq_left p,sub_zero]
    rcases le_total (x+a) L with e|e
    · rw [relief_zero e,mul_zero]
      exact mul_nonneg t n
    rw [relief_high e]
    linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (L-(x+a))) h.le,
      mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr p)]
  rw [relief_high p,relief_high (by linarith : L ≤ x+a),min_eq_right p,
    show L-(x+a) = (L-x)+(-a) by ring,exp_add,mul_comm a]
  apply mul_le_mul_of_nonneg_left _ h.le
  have g : exp (L-x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (-a)) (exp_pos (L-x)).le,
    mul_le_mul_of_nonneg_left g t]

theorem jump_delete (g : L ≤ x) (a : ℝ) :
    exp (L-x) * min a (x-L) ≤ relief L x-relief L (x-a) := by
  rw [relief_high g]
  rcases le_total a (x-L) with p|p
  · rw [min_eq_left p,relief_high (by linarith : L ≤ x-a),
      show L-(x-a) = L-x+a by ring,exp_add]
    linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp a) (exp_pos (L-x)).le]
  rw [min_eq_right p,relief_zero (by linarith : x-a ≤ L)]
  have e := mul_le_mul_of_nonneg_left (add_one_le_exp (x-L)) (exp_pos (L-x)).le
  rw [← exp_add,show L-x+(x-L) = 0 by ring,exp_zero] at e
  linarith only [e]

end FormalResearch.Discrete.Paths.Fan
