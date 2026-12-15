import FormalResearch.Discrete.FanBridgeColumn

/-!
# The column excess and the remaining row credit
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U : Finset I} {i a b : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P C : ℝ} {s : ℕ}
variable {t k : ℕ} {F : V → V → ℝ} {T : Scope 2 I} {z : Assignment 2 I V}

def brushGap (P : ℝ) (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) :=
  1 - (p 0).av (fun y => brushCut P (brushCol R (p 1) y))

def brushCredit (s : ℕ) (P : ℝ) (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) :=
  (p 1).av (fun x => brushL s P (brushRow R (p 0) x) 0)

def brushDelta (s : ℕ) (P : ℝ) (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) :=
  (p 1).av (fun x => (1 - brushL s P (brushRow R (p 0) x) 0) * brushRow R (p 0) x) / P

theorem brush_gap_bounds (hp : 0 < P) (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) :
    0 ≤ brushGap P p R ∧ brushGap P p R ≤ 1 := by
  unfold brushGap
  refine ⟨sub_nonneg.mpr (Law.av_bound _ fun _ => min_le_left _ _),?_⟩
  exact sub_le_self _ (av_nn _ fun _ => brush_cut_nn hp (brush_col _ _).1)

theorem brush_gap_excess (hp : 0 < P) (e : Paths.density p R = P) :
    (p 0).av (fun y => brushExc P (brushCol R (p 1) y)) = brushGap P p R := by
  unfold brushGap brushExc
  simp only [Law.av_sub,div_eq_inv_mul,Law.av_scale,(brush_means p R).2,e,
    inv_mul_cancel₀ hp.ne']

theorem brush_column_floor (hs : 2 ≤ s) (hp : 0 < P) (e : Paths.density p R = P) :
    P * (brushGap P p R + (1-brushGap P p R)^s) ≤
      (p 0).av (fun y => brushG s P (brushCol R (p 1) y) 0 * brushCol R (p 1) y) := by
  simp only [brush_G_exact hs hp,Law.av_scale,Law.av_add,brush_gap_excess hp e]
  apply mul_le_mul_of_nonneg_left _ hp.le
  rw [add_comm,add_le_add_iff_right,brushGap,sub_sub_cancel]
  have z := moment_gap (p 0) (q:=fun y => brushCut P (brushCol R (p 1) y))
    (fun y => brush_cut_nn hp (brush_col _ _).1) 0 s
  simpa only [moment,pow_zero,Law.av_const,mul_one,zero_add] using z

theorem brush_column_ceiling (hs : 2 ≤ s) (hp : 0 < P) (pl : P ≤ 1)
    (e : Paths.density p R = P) (hk : k ≤ s-1) :
    (p 0).av (fun y => brushG s P (brushCol R (p 1) y) k) ≤ 1-P*brushGap P p R := by
  rcases Nat.eq_zero_or_pos k with a|a
  · subst k
    have g := (p 0).av_le (f:=fun y => brushG s P (brushCol R (p 1) y) 0)
      (g:=fun y => brushCut P (brushCol R (p 1) y))
      (fun y => brush_G_untouched hs hp (brush_col _ _).1)
    have n := mul_le_of_le_one_left (brush_gap_bounds hp p R).1 pl
    unfold brushGap at n ⊢
    linarith only [g,n]
  have u := (p 0).av_le (f:=fun y => brushG s P (brushCol R (p 1) y) k)
    (g:=fun y => 1-P*brushExc P (brushCol R (p 1) y))
    (fun y => brush_G_pinned hp (brush_col _ _).1 (brush_col _ _).2 hk a)
  rw [Law.av_sub,Law.av_const,Law.av_scale,brush_gap_excess hp e] at u
  exact u

end FormalResearch.Discrete.Paths.Fan
