import FormalResearch.Discrete.FanStepStrict

/-!
# Rigidity of the neighboring comparison

A single surviving row is possible at the largest density only
on the extremizing shape. The two other cases pay strict losses.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P a b : ℝ}
variable {x B q : ℝ}

theorem scalar_step (v : 2 ≤ x) (r : stepRoom x d) (t : q ≤ widthQ x) (n : 0 ≤ q)
    (w : 1 ≤ B) (u : 0 < stepDefect x q ∨ 1 < B)
    (m : x*(1-P) ≤ B-1+2*x*stepDefect x q) :
    rowStep P (B/x) (stepGain x d) d q := by
  have f := step_compare v r t n w rfl u m
  have a : 0 < x-1 := by linarith
  have y : 0 < x := by linarith
  have z := (width_log v).1
  have l := sub_pos.mpr (width_range (by linarith : 1 ≤ x)).2.1
  have g : 0 ≤ q^d - q^(d+1) :=
    sub_nonneg.mpr (pow_le_pow_of_le_one n (t.trans (sub_pos.mp l).le) (Nat.le_succ d))
  unfold rowStep
  apply lt_of_mul_lt_mul_left _ y.le
  rw [← mul_assoc,mul_sub x 1,mul_one,mul_div_cancel₀ _ y.ne',mul_left_comm _ (stepGain x d),
    mul_add,mul_div_cancel₀ _ y.ne',← mul_assoc x,mul_sub x P,mul_div_cancel₀ _ y.ne']
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (sub_le_sub_left w _) g) ?_
  have eq : q^d-q^(d+1) = q^d*((1+stepDefect x q)*(1-widthQ x)) := by
    rw [← step_defect_id v q,pow_succ]; ring
  rw [eq,stepGain,div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
  linarith only [mul_lt_mul_of_pos_left f (mul_pos a l)]

theorem irregular_step [Nontrivial V] (hp : 0 < P) (pl : P < 1)
    (e : Paths.density (uniformPair V) R = P) (hd : 2 ≤ d)
    (r : stepRoom (Fintype.card V) d) (u : ¬widthRows R) :
    starContrast (uniformPair V) R d (d+1) < 1+stepGain (Fintype.card V) d := by
  let x := (Fintype.card V:ℝ)
  have v : 2 ≤ x := by unfold x; exact_mod_cast (Fintype.one_lt_card (α:=V))
  have n : 0 < x := by linarith
  by_cases a : P ≤ (x-1)/x
  · have c : 1/x ≤ surviving (uniformPair V) R P := by
      rw [div_le_iff₀ n,mul_comm]
      exact width_count e
    apply contrast_from_rows hd hp pl e (step_gain_pos v d) c
    intro i hi
    let q := rowMass (uniformPair V) R i / P
    have t : q ≤ widthQ x := (width_low hp pl e i hi).2
    have w := step_second_defect v (show q ≤ secondQ x from second_low hp a e i hi)
    have b : 0 < stepDefect x q := (by positivity : 0 < 1/x).trans_le w
    have m := step_mesh_loss v pl t (step_row_mesh hp e i hi)
    apply scalar_step v r t (div_nonneg (Law.mass_nonneg _ _) hp.le) le_rfl (Or.inl b)
    linarith only [mul_le_mul_of_nonneg_left (show 1-P ≤ 2*stepDefect x q by linarith only [m,w]) n.le]
  have z : 2 ≤ x*surviving (uniformPair V) R P := by
    rcases width_cases hp pl e with t|t|t
    · exact False.elim (u (width_regular_iff.mp t))
    · exact t
    · exact False.elim (a t)
  have c : 2/x ≤ surviving (uniformPair V) R P := by
    rw [div_le_iff₀ n,mul_comm]
    exact z
  apply contrast_from_rows hd hp pl e (step_gain_pos v d) c
  intro i hi
  have t := (width_low hp pl e i hi).2
  apply scalar_step v r t (div_nonneg (Law.mass_nonneg _ _) hp.le)
    (by norm_num) (Or.inr (by norm_num))
  have g := mul_nonneg n.le (step_defect_nn v t)
  have f := (div_lt_iff₀ n).mp (lt_of_not_ge a)
  change x*(1-P) ≤ 2-1+2*x*_
  linarith only [g,f]

end FormalResearch.Discrete.Paths.Fan
