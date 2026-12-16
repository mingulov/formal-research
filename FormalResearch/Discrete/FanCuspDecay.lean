import FormalResearch.Discrete.FanCuspCover

/-!
# Simultaneous decay of all three terms at a prescribed scale
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {m M : ℕ} {X Y Z G T : V → Prop} {x y z u s t ε τ η ρ : ℝ}

theorem cusp_decay (v : 1 ≤ L) (y : 0 ≤ x)
    (o : x ≤ 1-1/t) (p : 0 < t) (j : t*a*log L ≤ b) :
    x^b*L^a ≤ 1 := by
  have u := zero_lt_one.trans_le v
  have e : x ≤ exp (-(1/t)) := by linarith only [o,add_one_le_exp (-(1/t))]
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ y e _) (by positivity)) ?_
  rw [← exp_nat_mul,← exp_log (pow_pos u a),log_pow,← exp_add,exp_le_one_iff]
  rw [mul_neg,← mul_div_assoc,mul_one]
  have l : (a:ℝ)*log L ≤ b/t := by
    rw [le_div_iff₀ p]
    linarith only [j]
  linarith only [l]

theorem cusp_ingredients (p : (3:ℝ) ≤ t) (q : 1 ≤ L) :
    ∃ x y z β : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < β ∧
      x+y+t*z=1 ∧ β/2+β+t*β=1 ∧
      β/2*x+(β*(1-x)+β*(t*(x+z)))=1/2 ∧ 2*z*L ≤ 1 ∧
      2*(x+z) ≤ 1-1/(2*t^2*L) ∧ β*(t+1) ≤ 1-1/(2*t+3) := by
  have j : 0 < t := by linarith only [p]
  have k := zero_lt_one.trans_le q
  let δ := 1/(4*t^2*L)
  let β := 2/(2*t+3)
  let x := 1/2-2*t*δ
  let y := 1/2-(2*t^2-3*t)*δ
  let z := (2*t-1)*δ
  have h : 0 < δ := by unfold δ;positivity
  have e : 4*t^2*L*δ=1 := by unfold δ;field_simp
  have f : 4*t^2*δ ≤ 1 := by
    linarith only [e,mul_le_mul_of_nonneg_right q (by positivity : 0 ≤ 4*t^2*δ)]
  refine ⟨x,y,z,β,?_,?_,?_,by unfold β;positivity,?_,?_,?_,?_,?_,?_⟩
  · unfold x
    linarith only [f,mul_le_mul_of_nonneg_right p (mul_pos j h).le,mul_pos j h]
  · unfold y
    linarith only [f,mul_pos j h]
  · exact mul_pos (by linarith only [p]) h
  · unfold x y z
    ring
  · unfold β
    field_simp
    ring
  · unfold β x z
    field_simp
    ring
  · unfold z
    linarith only [e,mul_le_mul_of_nonneg_right p
      (by positivity : 0 ≤ t*L*δ),mul_pos k h]
  · unfold x z δ
    field_simp
    apply le_of_eq
    ring
  unfold β
  field_simp
  linarith

end FormalResearch.Discrete.Paths.Fan
