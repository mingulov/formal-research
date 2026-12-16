import FormalResearch.Discrete.FanJumpRows

/-!
# A cardinality-density interpolation for changing star degree

Bound the retained mass of each individual row by the product of
two clipped factors, its weight and its normalized degree power.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P W : ℝ}
variable {D : Pattern 2 I E} {i j : I} {J : Finset I}
variable {ν : Law (Assignment 2 I V)} {d k : ℕ}

theorem tag_count_cap (p : Fin 2 → Law V) (P : ℝ) :
    tagCount p P ≤ min (Fintype.card V:ℝ) P⁻¹ := by
  apply le_min
  · have g := sum_le_sum (s:=univ) (fun v _ => (min_le_left (1:ℝ) ((p 1).p v / P)))
    simpa [tagCount,tagWeight] using g
  have g := sum_le_sum (s:=univ) (fun v _ => (min_le_right (1:ℝ) ((p 1).p v / P)))
  simpa only [tagCount,tagWeight,← sum_div,Law.total,one_div] using g

theorem tag_clipped (r : Rectangle D {i} J) (hp : 0 < P) (h : 0 < W) (w : W ≤ 1)
    (u : ∀ z, 0 < ν.p z → fits D R z) (t : AcceptsBudget D p P W ν) (v : V) :
    W * (ν.map (fun z => z 1 i)).p v ≤ tagWeight p P v * tagRatio p R P v ^ J.card := by
  let μ := ν.map (fun z => z 1 i)
  by_cases a : rowMass p R v/P ≤ 1
  · have z := retained_row r hp h u t v
    rw [tagRatio,min_eq_right a,tagWeight,min_mul_of_nonneg _ _
      (pow_nonneg (div_nonneg (show 0 ≤ rowMass p R v from Law.mass_nonneg _ _) hp.le) J.card),one_mul]
    refine le_min (tag_later r hp h u t v) ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm _ P,← mul_assoc]
    exact z
  rw [tagRatio,min_eq_left (le_of_not_ge a),one_pow,mul_one,tagWeight]
  refine le_min ?_ (tag_earlier r hp h t v)
  exact (mul_le_of_le_one_left (μ.nn v) w).trans (by
    rw [← Law.mass_single]; exact Law.mass_one _ _)

theorem jump_tangent {x y m t : ℝ} (n : 0 ≤ x) (g : 0 ≤ y) (a : 0 ≤ m)
    (u : 0 ≤ t) (w : x ≤ m*y^d) :
    ((d:ℝ)+1)*t*x ≤ (d:ℝ)*(x*y) + t^(d+1)*m := by
  have b := tangent g u (d+1)
  simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ y] at b
  rcases le_total 0 (((d:ℝ)+1)*t-(d:ℝ)*y) with z|z
  · linarith only [mul_le_mul_of_nonneg_left w z,mul_le_mul_of_nonneg_left b a]
  linarith only [mul_nonpos_of_nonpos_of_nonneg z n,mul_nonneg (pow_nonneg u (d+1)) a]

end FormalResearch.Discrete.Paths.Fan
