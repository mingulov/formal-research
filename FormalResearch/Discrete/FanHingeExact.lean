import FormalResearch.Discrete.FanHingeCap

/-!
# The full two-sided shape at the saturation threshold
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

theorem hinge_peak_compare (v : 2 ≤ a) (w : a ≤ b) (k : 1 ≤ d)
    (p : 1 < y) (n : y < 2) (i : y^a=cliffBase a y) (l : (hingeGap b d y)^2 ≤ d) :
    hingePeak a b d y ≤ hingeDown a y*mesaFactor a b d ∧
      mesaFactor a b d ≤ hingeUp a y*hingePeak a b d y := by
  have b' : 1 ≤ b := by omega
  have yp := zero_lt_one.trans p
  have s : 0 < hingeDelta a y := hinge_distance v p n i
  obtain ⟨_,r,j,_,_,t,_,_⟩ := mesa_data a b' k
  obtain ⟨f,g⟩ := hinge_peak_rate b' k yp i rfl l
  have h := hinge_floor v k yp r s rfl l j (H:=mesaH a b d) rfl f
  have x := hinge_cap (L:=mesaL b) v k yp r t (H:=mesaH a b d) rfl l g
  obtain ⟨z,_,_,e⟩ := hinge_shape v yp k l rfl
  have m := hinge_base_log v k p r rfl l j z e
  have u : hingeBill a y ≤ hingeUp a y := le_max_left _ _
  have q : 0 < hingeDown a y := by unfold hingeDown hingeSlack;positivity
  exact ⟨h.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) q.le),
    max_le ((hinge_gauge a b' k).1.trans (m.trans
      (mul_le_mul_of_nonneg_right u (mul_nonneg (pow_pos r _).le z.le)))) x⟩

/-- Within square-root displacement at saturation, the
order changes from exponential on the left to polynomial on the right. -/
theorem hinge_peak (v : 2 ≤ a) (w : a ≤ b) (k : 1 ≤ d) (o : Bool)
    (p : 1 < y) (n : y < 2) (i : y^a=cliffBase a y) (l : (hingeGap b d y)^2 ≤ d) :
    hingePeak a b d y/(hingeDown a y*mesaDown a) ≤ cliffValue a b d o ∧
      cliffValue a b d o ≤ mesaUp a*hingeUp a y*hingePeak a b d y := by
  obtain ⟨f,g⟩ := hinge_peak_compare v w k p n i l
  obtain ⟨r,t⟩ := mesa_exact v w k o
  have h : 0 < hingeDown a y := by unfold hingeDown hingeSlack;positivity
  have m := (mesa_data a (b:=b) (by omega) k).2.2.2.2.2.2.2
  have x : 1 ≤ mesaFactor a b d := m.trans (le_max_left _ _)
  have q := pos_of_mul_pos_left ((cliff_positive v w k o).trans_le t) (zero_le_one.trans x)
  rw [div_le_iff₀ (mesa_down _)] at r
  rw [div_le_iff₀ (mul_pos h (mesa_down a)),mul_left_comm (cliffValue a b d o),
    mul_assoc (mesaUp a)]
  exact ⟨f.trans (mul_le_mul_of_nonneg_left r h.le),t.trans (mul_le_mul_of_nonneg_left g q.le)⟩

end FormalResearch.Discrete.Paths.Fan
