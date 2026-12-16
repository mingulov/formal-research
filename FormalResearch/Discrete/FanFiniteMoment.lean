import FormalResearch.Discrete.FanFiniteEscape

/-!
# The unnormalised power sum on a set of labels
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {q : Law V} {H : V → Prop}

def finitePower (q : Law V) (H : V → Prop) (d : ℕ) :=
  ∑ v ∈ univ.filter H, q.p v ^ d

theorem finite_power_nn (q : Law V) (H : V → Prop) (d : ℕ) : 0 ≤ finitePower q H d :=
  sum_nonneg fun _ _ => pow_nonneg (q.nn _) _

theorem finite_power_floor (q : Law V) (H : V → Prop) (hd : 1 ≤ d) :
    q.mass H ^ d ≤ (Fintype.card V:ℝ)^(d-1)*finitePower q H d := by
  have : Nonempty V := ⟨q.exists_pos.choose⟩
  let f := fun v => if H v then q.p v else 0
  have a : ∀ v, 0 ≤ f v := by
    intro v
    unfold f
    split
    · exact q.nn _
    exact le_rfl
  have b : ∑ v, f v = q.mass H := by
    unfold Law.mass Law.av
    exact sum_congr rfl fun v _ => by simp [f,mul_ite]
  have c : ∑ v, f v ^ d = finitePower q H d := by
    rw [finitePower,sum_filter]
    exact sum_congr rfl fun v _ => by simp [f,ite_pow,zero_pow (show d ≠ 0 by omega)]
  have t := moment_gap (uniform V) a 0 d
  simp only [moment,zero_add,pow_zero,Law.av_const,mul_one] at t
  simp only [Law.av,uniform,← mul_sum,b,c,mul_pow] at t
  have n : 0 < (Fintype.card V:ℝ) := by positivity
  rw [inv_pow,inv_mul_le_iff₀ (pow_pos n _),← mul_assoc,
    show (Fintype.card V:ℝ)^d * (Fintype.card V:ℝ)⁻¹ = (Fintype.card V:ℝ)^(d-1) by
      conv_lhs => rw [show d = (d-1)+1 by omega,pow_succ]
      rw [mul_inv_cancel_right₀ n.ne']] at t
  exact t

theorem finite_power_pos (hd : 1 ≤ d) (h : 0 < q.mass H) : 0 < finitePower q H d := by
  have s := (pow_pos h _).trans_le (finite_power_floor q H hd)
  exact pos_of_mul_pos_right s (by positivity)

end FormalResearch.Discrete.Paths.Fan
