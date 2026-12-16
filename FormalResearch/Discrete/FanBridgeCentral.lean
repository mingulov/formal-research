import FormalResearch.Discrete.FanBridgeReserve

/-!
# Pinned central column: the row credit controls even a pinned singleton
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U : Finset I} {i a b : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P C : ℝ} {s : ℕ}
variable {t k : ℕ} {F : V → V → ℝ} {T : Scope 2 I} {z : Assignment 2 I V}

theorem brush_dom_row (hp : 0 < P) (hk : k ≤ s-1) (p : Fin 2 → Law V)
    (R : (Fin 2 → V) → Prop) (t : ℕ) (x y : V) :
    P * brushBill s P p R (brushTilt s P p R) t k x y ≤
      brushL s P (brushRow R (p 0) x) t * brushMark R x y := by
  rw [brush_decompose hp,mul_comm (brushMark ..)]
  exact mul_le_of_le_one_right
    (mul_nonneg (brush_L_nn hp (brush_row _ _).1 _ _) (brush_mark_nn R x y))
    (brush_G_bounds hp (brush_col _ _).1 hk).2

theorem brush_dom_col (hp : 0 < P) (hk : k ≤ s-1) (p : Fin 2 → Law V)
    (R : (Fin 2 → V) → Prop) (x y : V) :
    P * brushBill s P p R (brushTilt s P p R) 0 k x y ≤
      brushG s P (brushCol R (p 1) y) k * brushMark R x y := by
  rw [brush_decompose hp,mul_comm (brushG ..)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (brush_mark_nn R x y) (brush_L_zero hp s _))
    (brush_G_bounds hp (brush_col _ _).1 hk).1

theorem brush_dom_spine (hs : 2 ≤ s) (hp : 0 < P) (hk : k ≤ s-1) (p : Fin 2 → Law V)
    (R : (Fin 2 → V) → Prop) (t : ℕ) (x y : V) :
    P^s * brushBill s P p R (brushTilt s P p R) t k x y ≤
      P^(s-1) * brushL s P (brushRow R (p 0) x) t := by
  have a := (brush_dom_row hp hk p R t x y).trans
    (mul_le_of_le_one_right (brush_L_nn hp (brush_row _ _).1 _ _) (brush_mark_one R x y))
  simpa only [← mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ s)]
    using mul_le_mul_of_nonneg_left a (pow_nonneg hp.le (s-1))

theorem brush_both_pinned (hs : 2 ≤ s) (hp : 0 < P) (pl : P ≤ 1)
    (ht : t ≤ 1) (hk : k ≤ s-1) (p : Fin 2 → Law V)
    (R : (Fin 2 → V) → Prop) (x y : V) :
    P^(1+s) * brushBill s P p R (brushTilt s P p R) t k x y ≤ P := by
  rw [pow_add,pow_one,mul_assoc]
  exact mul_le_of_le_one_right hp.le
    ((brush_dom_spine hs hp hk p R t x y).trans (brush_L_full hs hp pl ht _))

theorem brush_column_pinned (hs : 2 ≤ s) (hp : 0 < P) (pl : P ≤ 1)
    (e : Paths.density p R = P) (ht : t ≤ 1) (hk : k ≤ s-1) (w : BrushBudget s P p R C)
    (y : V) : P^s * (p 1).av
      (fun x => brushBill s P p R (brushTilt s P p R) t k x y) ≤ C := by
  rw [← Law.av_scale]
  refine ((p 1).av_le (fun x => brush_dom_spine hs hp hk p R t x y)).trans ?_
  rcases Nat.eq_zero_or_pos t with z|z
  · subst t
    refine le_trans ?_ w.unit
    apply Law.av_bound
    intro x
    refine (mul_le_of_le_one_right (by positivity) (brush_L_zero hp s _)).trans ?_
    simpa only [pow_one] using pow_le_pow_of_le_one hp.le pl (show 1 ≤ s-1 by omega)
  rw [show t=1 by omega]
  refine ((p 1).av_le (fun x => brush_L_one hs hp (brush_row (R:=R) (p 0) x).2)).trans ?_
  rw [Law.av_add,Law.av_sub,Law.av_const,Law.av_const,(brush_means p R).1,e]
  exact w.row

end FormalResearch.Discrete.Paths.Fan
