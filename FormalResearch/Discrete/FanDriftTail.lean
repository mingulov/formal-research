import FormalResearch.Discrete.FanDriftShape

/-!
# Logarithmic correction on the two sides of the shift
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

def driftTail (a : ℕ) (γ δ t : ℝ) :=
  if δ ≤ 0 then t^(γ*δ) else (log t)^a

def driftPenalty (δ : ℝ) := |log δ|+|log (1+δ)|

theorem drift_tail (a : ℕ) (γ δ : ℝ) (n : 0 < z) (p : 1 ≤ log z) :
    0 < driftTail a γ δ z ∧
    |log (hingeShape a γ (δ*log z))-log (driftTail a γ δ z)| ≤ a*driftPenalty δ := by
  have i := zero_lt_one.trans_le p
  unfold driftTail hingeShape driftPenalty
  rcases le_or_gt δ 0 with h|h
  · rw [if_pos h,if_pos (mul_nonpos_of_nonpos_of_nonneg h i.le),log_exp,log_rpow n,
      ← mul_assoc,sub_self,abs_zero]
    exact ⟨by positivity,by positivity⟩
  rw [if_neg h.not_ge,if_neg (mul_pos h i).not_ge,log_pow,log_pow,← mul_sub,
    abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) a)]
  refine ⟨by positivity,mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)⟩
  rw [← log_div (by positivity) i.ne']
  have b : δ ≤ (1+δ*log z)/log z := (le_div_iff₀ i).mpr (le_add_of_nonneg_left zero_le_one)
  have c : (1+δ*log z)/log z ≤ 1+δ :=
    (div_le_iff₀ i).mpr (by linarith only [p])
  have l := log_le_log h b
  have r := log_le_log (by positivity) c
  exact abs_le.mpr ⟨by linarith only [l,neg_le_abs (log δ),abs_nonneg (log (1+δ))],
    by linarith only [r,le_abs_self (log (1+δ)),abs_nonneg (log δ)]⟩

end FormalResearch.Discrete.Paths.Fan
