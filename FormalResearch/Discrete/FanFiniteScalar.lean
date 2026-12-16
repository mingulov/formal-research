import FormalResearch.Discrete.FanFiniteWeight

/-!
# Balancing the grid price at the alphabet-limited exponential rate
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {m : ℕ} [NeZero m] {ε u : ℝ}

theorem finite_collision (l : 1 ≤ 2*(m:ℝ)*γ^a) (d : ℕ) :
    γ^a + (d:ℝ)/m ≤ (1+2*d)*γ^a := by
  have n : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have r : (d:ℝ)/m ≤ 2*d*γ^a := by
    rw [div_le_iff₀ n]
    linarith only [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) d)]
  linarith only [r]

theorem finite_scalar (g : 0 ≤ γ) (l : 1 ≤ 2*(m:ℝ)*γ^a) (q : 0 ≤ Q)
    (y : 0 ≤ u) (hn : 0 ≤ h) (t : Q^d*h*γ^d ≤ P^(d+1)) :
    h^a * (u*Q^a * (γ^a + (d:ℝ)/m))^d ≤
      (u*(1+2*d))^d * P^(a*d+a) := by
  calc
    _ ≤ h^a * (u*Q^a * ((1+2*d)*γ^a))^d := by
      gcongr
      exact finite_collision l d
    _ = (u*(1+2*d))^d * (Q^d*h*γ^d)^a := by
      simp only [mul_pow,← pow_mul]; ring
    _ ≤ (u*(1+2*d))^d * (P^(d+1))^a := by gcongr
    _ = _ := by rw [← pow_mul,show (d+1)*a = a*d+a by ring]

end FormalResearch.Discrete.Paths.Fan
