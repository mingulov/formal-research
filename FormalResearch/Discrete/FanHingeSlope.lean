import FormalResearch.Discrete.FanHingeScale

/-!
# First variation of the mixed obstruction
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

theorem hinge_slope (a : ℕ) (p : 0 < y) (i : 0 < x) :
    cliffBase a x = cliffBase a y *
      ((1-hingeBeta a y)+hingeBeta a y*exp (log x-log y)) := by
  rw [(cliff_base a i).2,(cliff_base a p).2,exp_sub,exp_log i,exp_log p]
  unfold hingeBeta
  field_simp
  ring

theorem hinge_transfer (a : ℕ) (k : 1 ≤ d) (p : 0 < y) (i : 0 < x)
    (n : q=(d:ℝ)*log y-log (x^d)) (l : q^2 ≤ d) :
    cliffBase a y^d * exp (-(hingeBeta a y)*q) ≤ cliffBase a x^d ∧
      cliffBase a x^d ≤ exp 1 * (cliffBase a y^d * exp (-(hingeBeta a y)*q)) := by
  have e : q= -(d*(log x-log y)) := by rw [n,log_pow];ring
  obtain ⟨r,t⟩ := hinge_beta a p
  obtain ⟨u,v⟩ := hinge_repeat r t (hinge_window k e l) e l k
  rw [hinge_slope a p i,mul_pow,mul_left_comm (exp 1),← exp_add,
    show 1+ -hingeBeta a y*q=1-hingeBeta a y*q by ring]
  have w := (pow_pos (cliff_base a p).1 d).le
  exact ⟨mul_le_mul_of_nonneg_left u w,mul_le_mul_of_nonneg_left v w⟩

end FormalResearch.Discrete.Paths.Fan
