import FormalResearch.Discrete.FanBridgeRow

/-!
# The tilted mass pays all four clipping costs simultaneously
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U : Finset I} {i a b : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P C : ℝ} {s : ℕ}
variable {t k : ℕ} {F : V → V → ℝ} {T : Scope 2 I} {z : Assignment 2 I V}

theorem brush_scaled_normal (hp : 0 < P) (p : Fin 2 → Law V)
    (R : (Fin 2 → V) → Prop) (s : ℕ) :
    P * brushTotal s P p R (brushTilt s P p R) =
      brushSum p R (fun x y =>
        brushL s P (brushRow R (p 0) x) 0 * brushG s P (brushCol R (p 1) y) 0) := by
  unfold brushTotal brushSum
  rw [← Law.av_scale]
  apply Law.av_congr
  intro x _
  rw [← Law.av_scale]
  apply Law.av_congr
  intro y _
  rw [brush_decompose hp,mul_assoc]

theorem brush_reserve (hs : 2 ≤ s) (hp : 0 < P) (e : Paths.density p R = P) :
    brushGap P p R + (1-brushGap P p R)^s ≤
      brushTotal s P p R (brushTilt s P p R) + brushDelta s P p R := by
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add P (brushTotal ..),brush_scaled_normal hp,brushDelta,mul_div_cancel₀ _ hp.ne']
  refine (brush_column_floor hs hp e).trans ?_
  rw [← brush_sum_right p R (fun y => brushG s P (brushCol R (p 1) y) 0),
    ← brush_sum_left p R (fun x => 1 - brushL s P (brushRow R (p 0) x) 0),
    ← brush_sum_add]
  apply brush_sum_le
  intro x y _ v
  linarith only [mul_nonneg (sub_nonneg.mpr (brush_L_zero hp s (brushRow R (p 0) x)))
    (sub_nonneg.mpr (brush_G_bounds hp v.le (show 0 ≤ s-1 by omega)).2)]

structure BrushBudget (s : ℕ) (P : ℝ) (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (M : ℝ) : Prop where
  unit : P ≤ M
  row : 1-P+P^s ≤ M
  column : 1-P*brushGap P p R ≤ M
  credit : brushCredit s P p R ≤ M
  total : brushTotal s P p R (brushTilt s P p R) ≤ M

theorem brush_budget (hs : 2 ≤ s) (hp : 0 < P) (pl : P < 1) (e : Paths.density p R = P)
    (b : P^(s-1) ≤ retained s) :
    0 < brushTotal s P p R (brushTilt s P p R) ∧
    BrushBudget s P p R (loss s * brushTotal s P p R (brushTilt s P p R)) := by
  have h := (retained_spec hs).1
  have z := (brush_gap_bounds hp p R).2
  have u := brush_reserve hs hp e
  have v := brush_delta_error hs hp pl e
  have d := brush_tangent hs z
  obtain ⟨l,r,c⟩ := brush_buffer hs hp pl b z
  have a : retained s * P ≤ brushTotal s P p R (brushTilt s P p R) := by
    linarith only [u,v,d,l]
  have q := (mul_pos h hp).trans_le a
  refine ⟨q,?_⟩
  constructor
  · exact (le_inv_mul_iff₀ h).mpr a
  · rw [loss,le_inv_mul_iff₀ h]
    linarith only [u,v,d,r]
  · rw [loss,le_inv_mul_iff₀ h]
    linarith only [u,v,c]
  · rw [loss,le_inv_mul_iff₀ h]
    linarith only [u,d,brush_delta_credit hs hp b p R]
  exact le_mul_of_one_le_left q.le (loss_ge hs)

end FormalResearch.Discrete.Paths.Fan
