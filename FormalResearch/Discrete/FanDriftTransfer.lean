import FormalResearch.Discrete.FanDriftWindow

/-!
# Absorbing bounded logarithmic errors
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

def driftLoss (D L C : ℝ) := exp (C+|log D|+|log L|)

theorem drift_transfer (p : 0 < X) (i : 0 < Y) (m : 0 < Z)
    (_c : 0 ≤ C) (s : 0 < D) (f : Y/D ≤ Z) (g : Z ≤ L*Y)
    (h : |log Y-log X| ≤ C) :
    X/driftLoss D L C ≤ Z ∧ Z ≤ driftLoss D L C*X := by
  have v := pos_of_mul_pos_left (m.trans_le g) i.le
  have u := log_le_log (div_pos i s) f
  have w := log_le_log m g
  rw [log_div i.ne' s.ne'] at u
  rw [log_mul v.ne' i.ne'] at w
  obtain ⟨a,b⟩ := abs_le.mp h
  unfold driftLoss
  constructor
  · apply (log_le_log_iff (by positivity) m).mp
    rw [log_div p.ne' (exp_pos _).ne',log_exp]
    linarith only [a,u,le_abs_self (log D),abs_nonneg (log L)]
  apply (log_le_log_iff m (by positivity)).mp
  rw [log_mul (exp_pos _).ne' p.ne',log_exp]
  linarith only [b,w,le_abs_self (log L),abs_nonneg (log D)]

theorem drift_loss (D L : ℝ) (c : 0 ≤ C) : 1 ≤ driftLoss D L C :=
  one_le_exp (by positivity)

end FormalResearch.Discrete.Paths.Fan
