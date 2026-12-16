import FormalResearch.Discrete.FanHingeIndex

/-!
# A two-point log-sum comparison with explicit error
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {u v t s x y z g H B T N Z F q Y X c r : ℝ}
variable {bs ds : ℕ → ℕ} {o : Bool}

/-- Jensen and a second-order upper estimate, for either sign of the displacement. -/
theorem hinge_tangent (p : 0 ≤ β) (v : β ≤ 1) (h : |x| ≤ 1) :
    exp (β*x) ≤ (1-β)+β*exp x ∧
      (1-β)+β*exp x ≤ exp (β*x+x^2) := by
  have n := sub_nonneg.mpr v
  constructor
  · have l := mul_le_mul_of_nonneg_left (add_one_le_exp (-(β*x))) n
    have r := mul_le_mul_of_nonneg_left (add_one_le_exp (x+ -(β*x))) p
    rw [exp_add] at r
    apply le_of_mul_le_mul_right _ (exp_pos (-(β*x)))
    rw [← exp_add,add_neg_cancel,exp_zero]
    linarith only [l,r]
  have i := (abs_le.mp (abs_exp_sub_one_sub_id_le h)).2
  linarith only [add_one_le_exp (β*x+x^2),
    mul_le_mul_of_nonneg_left i p,mul_le_mul_of_nonneg_right v (sq_nonneg x)]

theorem hinge_repeat (p : 0 ≤ β) (v : β ≤ 1) (h : |x| ≤ 1)
    (n : q= -(d*x)) (l : q^2 ≤ d) (k : 1 ≤ d) :
    exp (-β*q) ≤ ((1-β)+β*exp x)^d ∧
      ((1-β)+β*exp x)^d ≤ exp (1-β*q) := by
  have i : (0:ℝ) < d := by exact_mod_cast k
  have j : (d:ℝ)*x^2 ≤ 1 := by
    apply le_of_mul_le_mul_left _ i
    rw [n] at l
    linarith only [l]
  obtain ⟨a,b⟩ := hinge_tangent p v h
  have s := pow_le_pow_left₀ (exp_pos _).le a d
  have t := pow_le_pow_left₀ ((exp_pos _).le.trans a) b d
  rw [← exp_nat_mul] at s t
  refine ⟨le_trans (exp_le_exp.mpr ?_) s,t.trans (exp_le_exp.mpr ?_)⟩ <;>
    rw [n] <;> linarith only [j]

end FormalResearch.Discrete.Paths.Fan
