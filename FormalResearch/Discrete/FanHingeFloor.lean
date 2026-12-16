import FormalResearch.Discrete.FanHingeCeiling

/-!
# Lower comparison uniformly over the entire second window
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

theorem hinge_floor (v : 2 ≤ a) (k : 1 ≤ d) (p : 0 < y)
    (n : 0 < B) (j : 0 < hingeDelta a y)
    (g : q=d*log y-log B) (l : q^2 ≤ d) (e : L=B*d)
    (h : H=mesaRise a B T)
    (r : B^a*exp (hingeGamma a y*q) ≤ T) :
    B^a*hingeShape a (hingeGamma a y) q ≤ hingeDown a y*mesaCap a d L B T H := by
  have s : 1 ≤ hingeSlack a y := one_le_exp (by positivity)
  have u : (2:ℝ)^a ≤ hingeDown a y := le_mul_of_one_le_right (by positivity) s
  have i := le_trans (one_le_pow₀ (by norm_num)) u
  have z := zero_lt_one.trans_le i
  obtain ⟨x,c,t,_⟩ := hinge_shape v p k l rfl
  have b := mul_le_mul_of_nonneg_left c (pow_pos n a).le
  rw [mul_left_comm] at b
  rw [← div_le_iff₀' z]
  refine le_min ((div_le_iff₀' z).mpr ?_) (le_min ((div_le_iff₀' z).mpr ?_)
    (le_min ((div_le_iff₀' z).mpr ?_) ((div_le_iff₀' z).mpr ?_)))
  · rw [e,mul_pow,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (t.trans
      (mul_le_mul_of_nonneg_right u (by positivity))) (pow_pos n a).le
  · rw [hingeDown,mul_assoc]
    exact b.trans (mul_le_mul_of_nonneg_left (hinge_ceiling p n g l j) (by positivity))
  · exact b.trans (mul_le_mul u r (by positivity) z.le)
  exact le_trans (le_mul_of_one_le_left (show 0 ≤ B^a*hingeShape a (hingeGamma a y) q
    by positivity) i) (mul_le_mul_of_nonneg_left (hinge_lift v p n h r) z.le)

end FormalResearch.Discrete.Paths.Fan
