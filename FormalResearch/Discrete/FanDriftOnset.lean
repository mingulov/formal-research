import FormalResearch.Discrete.FanDriftTransfer

/-!
# The first shifted maximum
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

def driftOnset (a b : ℕ) (ν : ℝ) :=
  ((b:ℝ)/log b) * (log b)^max 0 ((1/2)^a*(ν+2)-1)

theorem drift_max (u : |X-(z-t)| ≤ C) (v : |Y-(z-2*t+ρ*t)| ≤ C) (p : 0 ≤ t) :
    |max X Y - (z-t+max 0 (ρ-1)*t)| ≤ C := by
  obtain ⟨l,r⟩ := abs_le.mp u
  obtain ⟨f,g⟩ := abs_le.mp v
  have j : z-t+max 0 (ρ-1)*t=max (z-t) (z-2*t+ρ*t) := by
    rcases le_total ρ 1 with h|h
    · rw [max_eq_left (sub_nonpos.mpr h),zero_mul,add_zero,
        max_eq_left (by linarith only [mul_le_mul_of_nonneg_right h p] :
          z-2*t+ρ*t ≤ z-t)]
    rw [max_eq_right (sub_nonneg.mpr h),max_eq_right
      (by linarith only [mul_le_mul_of_nonneg_right h p] : z-t ≤ z-2*t+ρ*t)]
    ring
  rw [j]
  apply abs_le.mpr
  constructor
  · have k : max (z-t) (z-2*t+ρ*t) ≤ max X Y+C := max_le (by linarith only [l,le_max_left X Y]) (by linarith only [f,le_max_right X Y])
    linarith only [k]
  rw [sub_le_iff_le_add]
  exact max_le (by linarith only [r,le_max_left (z-t) (z-2*t+ρ*t)])
    (by linarith only [g,le_max_right (z-t) (z-2*t+ρ*t)])

end FormalResearch.Discrete.Paths.Fan
