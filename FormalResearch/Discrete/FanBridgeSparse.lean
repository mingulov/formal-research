import FormalResearch.Discrete.FanBridgeCentral

/-!
# The sparse sampler pays all pins, including all correlations
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U : Finset I} {i a b : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P C : ℝ} {s : ℕ}
variable {t k : ℕ} {F : V → V → ℝ} {T : Scope 2 I} {z : Assignment 2 I V}

theorem brush_leaf_pinned (hp : 0 < P) (hk : k ≤ s-1) (p : Fin 2 → Law V)
    (R : (Fin 2 → V) → Prop) (x : V) :
    P * (p 0).av (brushBill s P p R (brushTilt s P p R) 1 k x) ≤
      P * brushL s P (brushRow R (p 0) x) 0 := by
  rw [← Law.av_scale,← brush_L_switch]
  refine ((p 0).av_le (brush_dom_row hp hk p R 1 x)).trans_eq ?_
  rw [Law.av_scale]
  rfl

theorem brush_row_pinned (hs : 2 ≤ s) (hp : 0 < P) (pl : P ≤ 1)
    (e : Paths.density p R = P) (ht : t ≤ 1) (hk : k ≤ s-1)
    (w : BrushBudget s P p R C) (x : V) :
    P * (p 0).av (brushBill s P p R (brushTilt s P p R) t k x) ≤ C := by
  rcases Nat.eq_zero_or_pos t with z|z
  · subst t
    rw [← Law.av_scale]
    refine le_trans ?_ ((brush_column_ceiling hs hp pl e hk).trans w.column)
    apply Law.av_le
    intro y
    exact (brush_dom_col hp hk p R x y).trans
      (mul_le_of_le_one_right (brush_G_bounds hp (brush_col _ _).1 hk).1
        (brush_mark_one R x y))
  rw [show t=1 by omega]
  exact (brush_leaf_pinned hp hk p R x).trans
    ((mul_le_of_le_one_right hp.le (brush_L_zero hp s _)).trans w.unit)

theorem brush_spokes_pinned (hp : 0 < P) (hk : k ≤ s-1) (a : 1 ≤ k)
    (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (y : V) :
    (p 1).av (fun x => brushBill s P p R (brushTilt s P p R) 0 k x y) ≤
      brushCut P (brushCol R (p 1) y) := by
  apply le_of_mul_le_mul_left _ hp
  rw [← Law.av_scale]
  refine ((p 1).av_le (fun x => brush_dom_col hp hk p R x y)).trans ?_
  rw [Law.av_scale]
  exact brush_G_price hp (brush_col _ _).1 hk a

theorem brush_free (hp : 0 < P) (pl : P ≤ 1) (ht : t ≤ 1) (hk : k ≤ s-1)
    (w : BrushBudget s P p R C) :
    (p 1).av (fun x => (p 0).av
      (brushBill s P p R (brushTilt s P p R) t k x)) ≤ C := by
  rcases Nat.eq_zero_or_pos t with z|z
  · subst t
    rcases Nat.eq_zero_or_pos k with a|a
    · subst k
      exact w.total
    rw [Law.av_comm]
    refine ((p 0).av_le (brush_spokes_pinned hp hk a p R)).trans ?_
    refine le_trans ?_ w.column
    have n := mul_le_of_le_one_left (brush_gap_bounds hp p R).1 pl
    unfold brushGap at n ⊢
    linarith only [n]
  rw [show t=1 by omega]
  refine le_trans ?_ w.credit
  apply Law.av_le
  intro x
  exact le_of_mul_le_mul_left (brush_leaf_pinned hp hk p R x) hp

theorem brush_sparse_offer (hs : 2 ≤ s) (hp : 0 < P) (pl : P ≤ 1)
    (e : Paths.density p R = P) (w : BrushBudget s P p R C) :
    BrushOffer s P p R (brushTilt s P p R) C :=
  ⟨fun _ _ ht hk => brush_free hp pl ht hk w,
   fun _ _ ht hk => brush_row_pinned hs hp pl e ht hk w,
   fun _ _ ht hk => brush_column_pinned hs hp pl e ht hk w,
   fun _ _ ht hk x y => (brush_both_pinned hs hp pl ht hk p R x y).trans w.unit⟩

end FormalResearch.Discrete.Paths.Fan
