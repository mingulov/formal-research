import FormalResearch.Discrete.FanDriftPeak

/-!
# The complete second transition for bounded rounding error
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
variable {ν ρ ζ σ : ℝ}

/-- The complete log-log phase split at the second exponent
threshold, including the exact boundary coefficient -2. -/
theorem drift_peak (v : 2 ≤ a) (w : Tendsto bs atTop atTop)
    (p : 1 < y) (n : y < 2) (i : y^a=cliffBase a y)
    (h : driftAim bs ds y ν) (o : Bool) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ j in atTop,
      driftPeak a (bs j) y ν / K ≤ cliffValue a (bs j) (ds j) o ∧
        cliffValue a (bs j) (ds j) o ≤ K * driftPeak a (bs j) y ν := by
  obtain ⟨C,c,t⟩ := drift_window w p h
  have l := zero_le_one.trans c
  have u : 0 ≤ (a:ℝ)*(2*C+driftPenalty (ν+2)) := by unfold driftPenalty;positivity
  refine ⟨_,drift_loss (hingeDown a y*mesaDown a) (mesaUp a*hingeUp a y) u,?_⟩
  filter_upwards [t,w.eventually_ge_atTop a] with j q b
  obtain ⟨r,s,m⟩ := drift_peak_log v (zero_lt_one.trans p) q
  obtain ⟨x,z⟩ := hinge_peak v b q.count o p n i q.window
  have e : 0 < hingeDown a y := by unfold hingeDown hingeSlack;positivity
  exact drift_transfer r s (cliff_positive v b q.count o) u (mul_pos e (mesa_down a)) x z m

end FormalResearch.Discrete.Paths.Fan
