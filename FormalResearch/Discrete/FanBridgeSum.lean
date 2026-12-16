import FormalResearch.Discrete.FanBridgeBuffer

/-!
# Averaging over the central edge without a positivity assumption on atoms
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U : Finset I} {i a b : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P C : ℝ} {s : ℕ}
variable {t k : ℕ} {F : V → V → ℝ} {T : Scope 2 I} {z : Assignment 2 I V}

def brushSum (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (f : V → V → ℝ) :=
  (p 1).av (fun x => (p 0).av (fun y => brushMark R x y * f x y))

theorem brush_sum_left (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (f : V → ℝ) :
    brushSum p R (fun x _ => f x) = (p 1).av (fun x => f x * brushRow R (p 0) x) := by
  apply Law.av_congr
  intro x _
  rw [brushRow,← Law.av_scale]
  exact Law.av_congr _ fun _ _ => mul_comm _ _

theorem brush_sum_right (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (f : V → ℝ) :
    brushSum p R (fun _ y => f y) = (p 0).av (fun y => f y * brushCol R (p 1) y) := by
  rw [brushSum,Law.av_comm]
  apply Law.av_congr
  intro y _
  rw [brushCol,← Law.av_scale]
  exact Law.av_congr _ fun _ _ => mul_comm _ _

theorem brush_sum_const (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (c : ℝ) :
    brushSum p R (fun _ _ => c) = c * Paths.density p R := by
  rw [brush_sum_left p R (fun _ => c),Law.av_scale,(brush_means p R).1]

theorem brush_sum_add (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (f g : V → V → ℝ) :
    brushSum p R (fun x y => f x y + g x y) = brushSum p R f + brushSum p R g := by
  simp only [brushSum,mul_add,Law.av_add]

theorem brush_sum_scale (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (c : ℝ) (f : V → V → ℝ) :
    brushSum p R (fun x y => c * f x y) = c * brushSum p R f := by
  simp only [brushSum,mul_left_comm (brushMark R _ _) c,Law.av_scale]

theorem brush_sum_le {f g : V → V → ℝ}
    (h : ∀ x y, 0 < brushRow R (p 0) x → 0 < brushCol R (p 1) y → f x y ≤ g x y) :
    brushSum p R f ≤ brushSum p R g := by
  apply av_support_le
  intro x hx
  apply av_support_le
  intro y hy
  by_cases a : R (sides x y)
  · have q : 0 < brushRow R (p 0) x := by
      have v := ((p 0).mass_single y).symm
      exact (hy.trans_eq v).trans_le ((p 0).mass_le (B:=fun t => R (sides x t))
        (fun t b => b.symm ▸ a))
    have b : 0 < brushCol R (p 1) y := by
      have v := ((p 1).mass_single x).symm
      exact (hx.trans_eq v).trans_le ((p 1).mass_le (B:=fun t => R (sides t y))
        (fun t c => c.symm ▸ a))
    exact mul_le_mul_of_nonneg_left (h x y q b) (brush_mark_nn R x y)
  simp [brushMark,a]

theorem brush_sum_normal (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (F : V → V → ℝ) (s : ℕ) (P : ℝ) :
    brushTotal s P p R F = brushSum p R
      (fun x y => F x y * brushRow R (p 0) x * brushCol R (p 1) y ^ (s-1)) := by
  apply Law.av_congr
  intro x _
  apply Law.av_congr
  intro y _
  simp only [brushBill,pow_zero,one_mul,Nat.sub_zero,pow_one,mul_assoc]

end FormalResearch.Discrete.Paths.Fan
