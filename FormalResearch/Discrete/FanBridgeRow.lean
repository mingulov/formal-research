import FormalResearch.Discrete.FanBridgeMeans

/-!
# Two simultaneous bounds on the clipped singleton mass
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U : Finset I} {i a b : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P C : ℝ} {s : ℕ}
variable {t k : ℕ} {F : V → V → ℝ} {T : Scope 2 I} {z : Assignment 2 I V}

variable {r : ℝ}

theorem brush_row_cap (hp : 0 < P) (s : ℕ) (r : ℝ) :
    (1 - brushL s P r 0)*r ≤ P^s * (1 - brushL s P r 0) := by
  rcases le_total r (P^s) with a|a
  · rw [mul_comm (1-_)]
    exact mul_le_mul_of_nonneg_right a (sub_nonneg.mpr (brush_L_zero hp s r))
  simp [brushL,max_eq_right a,(lt_of_lt_of_le (pow_pos hp s) a).ne']

theorem brush_row_square (hp : 0 < P) (pl : P ≤ 1) (hr : r ≤ 1) (s : ℕ) :
    (4*(1-P^s)) * ((1 - brushL s P r 0)*r) ≤ P^s * (1-r) := by
  rcases le_total r (P^s) with a|a
  · have u := pow_pos hp s
    have v : 4*((1 - brushL s P r 0)*r) ≤ P^s := by
      simp only [brushL,pow_zero,one_mul,Nat.sub_zero,pow_one,max_eq_left a]
      field_simp
      nlinarith only [sq_nonneg (P^s-2*r)]
    linarith only [mul_le_mul_of_nonneg_left v (sub_nonneg.mpr (pow_le_one₀ (n:=s) hp.le pl)),
      mul_le_mul_of_nonneg_left a u.le]
  simp only [brushL,pow_zero,one_mul,Nat.sub_zero,pow_one,max_eq_right a,
    div_self (lt_of_lt_of_le (pow_pos hp s) a).ne',sub_self,zero_mul,mul_zero]
  exact mul_nonneg (pow_nonneg hp.le s) (sub_nonneg.mpr hr)

theorem brush_delta_credit (hs : 2 ≤ s) (hp : 0 < P) (b : P^(s-1) ≤ retained s)
    (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) :
    brushDelta s P p R ≤ retained s * (1-brushCredit s P p R) := by
  have g := (p 1).av_le (fun x => brush_row_cap hp s (brushRow R (p 0) x))
  rw [Law.av_scale,Law.av_sub,Law.av_const] at g
  have n : 0 ≤ 1-brushCredit s P p R :=
    sub_nonneg.mpr (Law.av_bound _ fun x => brush_L_zero hp s _)
  rw [brushDelta,div_le_iff₀ hp]
  refine g.trans ?_
  rw [mul_right_comm (retained s)]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ s)]
      using mul_le_mul_of_nonneg_right b hp.le) n

theorem brush_delta_error (hs : 2 ≤ s) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) : brushDelta s P p R ≤ brushError s P := by
  have g := (p 1).av_le (fun x => brush_row_square hp pl.le (brush_row (R:=R) (p 0) x).2 s)
  rw [Law.av_scale,Law.av_scale,Law.av_sub,Law.av_const,(brush_means p R).1,e,
    ← brush_geom_eq] at g
  rw [brushDelta,brushError,div_le_div_iff₀ hp (mul_pos (by norm_num) (brush_geom_pos hs hp)),
    ← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ s)]
  apply le_of_mul_le_mul_right _ (sub_pos.mpr pl)
  linarith only [g]

end FormalResearch.Discrete.Paths.Fan
