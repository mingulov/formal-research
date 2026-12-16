import FormalResearch.Discrete.FanHingeExact

/-!
# Rounded logarithmic regimes for the original integer widths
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

/-- Fixed coefficient of the log-log shift, with any bounded rounding error. -/
def driftAim (bs ds : ℕ → ℕ) (y ν : ℝ) : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ n in atTop,
    |(ds n:ℝ)*log y-(log (bs n)+ν*log (log (bs n)))| ≤ K

structure Drift (b d : ℕ) (y ν C : ℝ) : Prop where
  count : 1 ≤ d
  width : 1 ≤ b
  pos : 1 ≤ log (b:ℝ)
  large : 1 ≤ log (log (b:ℝ))
  index : |log (mesaL b)-(log b-log (log b))| ≤ C
  scale : |log (mesaB b d)-(log b-2*log (log b))| ≤ C
  gap : |hingeGap b d y-(ν+2)*log (log b)| ≤ C
  window : (hingeGap b d y)^2 ≤ d

theorem drift_small (p : 0 < K) :
    ∀ᶠ x : ℝ in atTop, K*(log x)^2 ≤ x := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop ((16*K)^2)] with x l h
  have j := zero_lt_one.trans_le l
  have m := log_le_sub_one_of_pos (by positivity : 0 < √(√x))
  rw [log_sqrt (sqrt_nonneg x),log_sqrt j.le] at m
  have t : log x ≤ 4*√(√x) := by linarith only [m]
  have f := pow_le_pow_left₀ (log_nonneg l) t 2
  rw [mul_pow,sq_sqrt (sqrt_nonneg x)] at f
  have q : 16*K ≤ √x := by nlinarith only [h,sq_sqrt j.le,sqrt_nonneg x]
  linarith only [mul_le_mul_of_nonneg_left f p.le,
    mul_le_mul_of_nonneg_right q (sqrt_nonneg x),sq_sqrt j.le]

theorem drift_index (w : 1 ≤ b) (l : 1 ≤ log (b:ℝ)) :
    |log (mesaL b)-(log b-log (log b))| ≤ 1 := by
  have i := zero_lt_one.trans_le l
  have k := log_le_sub_one_of_pos (by positivity : 0 < (1+log b)/log b)
  rw [log_div (by positivity) i.ne'] at k
  have n : (1+log b)/log b ≤ 2 := (div_le_iff₀ i).mpr (by linarith only [l])
  have t := log_le_log i (le_add_of_nonneg_left zero_le_one : log b ≤ 1+log b)
  rw [mesaL,gaugeIndex,log_div (by positivity) (by positivity)]
  exact abs_le.mpr ⟨by linarith only [k,n],by linarith only [t]⟩

end FormalResearch.Discrete.Paths.Fan
