import FormalResearch.Discrete.FanCuspDecay

/-!
# A common lower scale from three small events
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

theorem cusp_pay (p : 0 ≤ C) (q : 0 < L) (h : 1 ≤ C*((m+1)*x+(m+1)*y+m*z))
    (l : x*L^a ≤ 1) (d : y*L^a ≤ 1) (s : z*L^a ≤ 1) :
    L^a ≤ (3*m+2)*C := by
  have e : ((m+1)*x+(m+1)*y+m*z)*L^a ≤ 3*m+2 := by
    linarith only [mul_le_mul_of_nonneg_left l (by positivity : (0:ℝ) ≤ m+1),
      mul_le_mul_of_nonneg_left d (by positivity : (0:ℝ) ≤ m+1),
      mul_le_mul_of_nonneg_left s (Nat.cast_nonneg (α:=ℝ) m)]
  linarith only [mul_le_mul_of_nonneg_left e p,mul_le_mul_of_nonneg_right h (pow_pos q a).le]

theorem cusp_power (a : ℕ) (e : m+1=2^a) :
    (1/2:ℝ)^a * (m+1) = 1 := by
  have k : (m:ℝ)+1=2^a := by exact_mod_cast e
  rw [k,← mul_pow]
  norm_num

end FormalResearch.Discrete.Paths.Fan
