import FormalResearch.Discrete.FanHingeSlope

/-!
# Finite small-deviation estimate for the mixed term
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

theorem hinge_profile (a : ℕ) (w : 1 ≤ b) (k : 1 ≤ d)
    (p : 0 < y) (g : q=hingeGap b d y) (l : q^2 ≤ d) :
    cliffBase a y^d * exp (-(hingeBeta a y)*q) ≤ mesaT a b d ∧
      mesaT a b d ≤ exp 1 * (cliffBase a y^d * exp (-(hingeBeta a y)*q)) := by
  obtain ⟨_,_,_,i,e,_,_,_⟩ := mesa_data a w k
  have n : q=(d:ℝ)*log y-log (mesaX b d^d) := by rw [e];exact g
  have t := hinge_transfer a k p i n l
  rw [(cliff_base a i).2] at t
  exact t

theorem hinge_center (p : 0 < B) (i : 0 < y)
    (n : q=(d:ℝ)*log y-log B) :
    y^d=B*exp q := by
  rw [n,exp_sub,exp_nat_mul,exp_log i,exp_log p]
  field_simp

end FormalResearch.Discrete.Paths.Fan
