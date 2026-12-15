import FormalResearch.Discrete.FanStepLattice

/-!
# Quantitative loss outside the extremal profile

B is a lower bound for the number of high rows; we use either 1
or 2. At low density the defect ε compensates for the 1−p loss;
at high density the extra surviving row does that job instead.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {x q P B ε : ℝ} {d : ℕ}

theorem step_balance (v : 2 ≤ x) (r : stepRoom x d) (b : 1 ≤ B)
    (z : 0 ≤ ε) (t : 0 < ε ∨ 1 < B) :
    1+ε + widthQ x^d * (3*x*ε+2*(B-1)) < B * (1+(d:ℝ)/x^2 * ε) := by
  have n := sub_nonneg.mpr b
  have g : 0 ≤ (d:ℝ)/x^2 * ε := by positivity
  have u := le_mul_of_one_le_left g b
  rcases t with a|a
  · linarith only [mul_lt_mul_of_pos_right r.2 a,mul_le_mul_of_nonneg_right r.1.le n,u]
  · linarith only [mul_le_mul_of_nonneg_right r.2.le z,
      mul_lt_mul_of_pos_right r.1 (sub_pos.mpr a),u]

theorem step_factor (v : 2 ≤ x) (t : q ≤ widthQ x) (n : 0 ≤ q)
    (b : 1 ≤ B) (e : ε = stepDefect x q)
    (m : x*(1-P) ≤ B-1+2*x*ε) (d : ℕ) :
    (1+ε)*(1+(x-1)*widthQ x^(d+1)) ≤
      1+ε+widthQ x^d*(3*x*ε+2*(B-1)) + widthQ x^d*(x*P-B)*q := by
  have l := t.trans (width_range (by linarith : 1 ≤ x)).2.1.le
  have u : 0 ≤ ε := e.symm ▸ step_defect_nn v t
  have a : (1+ε)*widthQ x = q+ε := by
    rw [e]
    linarith only [step_defect_id v q]
  have z : 0 ≤ 2*(B-1)+2*x*ε := by
    have := sub_nonneg.mpr b
    have : 0 ≤ x := by linarith
    positivity
  have c : (x-1)*(q+ε) ≤ 3*x*ε+2*(B-1)+(x*P-B)*q := by
    linarith only [mul_le_mul_of_nonneg_right m n,mul_le_of_le_one_right z l,u]
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_left c (pow_nonneg (width_log v).1.le d),
    congrArg (fun y : ℝ => (x-1)*widthQ x^d*y) a]

theorem step_compare (v : 2 ≤ x) (r : stepRoom x d) (t : q ≤ widthQ x) (n : 0 ≤ q)
    (b : 1 ≤ B) (e : ε = stepDefect x q) (u : 0 < ε ∨ 1 < B)
    (m : x*(1-P) ≤ B-1+2*x*ε) :
    (1+ε)*q^d*(1+(x-1)*widthQ x^(d+1)) < widthQ x^d*(B+(x*P-B)*q^(d+1)) := by
  have z : 0 ≤ ε := e.symm ▸ step_defect_nn v t
  have c := (step_factor v t n b e m d).trans_lt
    (add_lt_add_left (step_balance v r b z u) (widthQ x^d*(x*P-B)*q))
  have a := step_defect_power v n t d
  rw [← e] at a
  rcases (pow_nonneg n d).eq_or_lt with k|k
  · rw [pow_succ q,← k]
    have w : 0 < B := by linarith
    have f := (width_log v).1
    simpa using (mul_pos (pow_pos f d) w)
  rw [pow_succ q]
  linarith only [mul_lt_mul_of_pos_left c k,mul_le_mul_of_nonneg_left a (zero_le_one.trans b)]

end FormalResearch.Discrete.Paths.Fan
