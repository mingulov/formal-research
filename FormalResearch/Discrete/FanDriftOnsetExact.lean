import FormalResearch.Discrete.FanDriftOnsetLog

/-!
# The actual delay at the first exponent threshold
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

/-- The actual onset is delayed by (2^a-2) log log b relative
to the first exponent threshold. Bounded rounding errors are allowed. -/
theorem drift_onset (v : 2 ≤ a) (w : Tendsto bs atTop atTop)
    (h : driftAim bs ds 2 ν) (o : Bool) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ n in atTop,
      driftOnset a (bs n) ν / K ≤ cliffValue a (bs n) (ds n) o ∧
        cliffValue a (bs n) (ds n) o ≤ K * driftOnset a (bs n) ν := by
  obtain ⟨C,c,t⟩ := drift_window w (by norm_num) h
  have l := zero_le_one.trans c
  have i : 0 ≤ 2*C := by positivity
  refine ⟨_,drift_loss (hingeLoss a*mesaDown a) (mesaUp a*exp 1) i,?_⟩
  filter_upwards [t,w.eventually_ge_atTop a] with n p b
  obtain ⟨r,s,u⟩ := drift_onset_log a p c
  obtain ⟨x,y⟩ := hinge_onset v b p.count o p.window
  exact drift_transfer r s (cliff_positive v b p.count o) i
    (mul_pos ((exp_pos _).trans_le (hinge_loss a).2) (mesa_down a)) x y u

end FormalResearch.Discrete.Paths.Fan
