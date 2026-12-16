import FormalResearch.Discrete.FanDichotomyExact

/-!
# The narrow density window controlling the binary polynomial correction
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {m : ℕ}

/-- A probe within 1/(4a) of one half sees the full polynomial correction. -/
theorem dichotomy_probe (m b : ℕ) :
    ∃ P : ℝ, 0 < P ∧ P < 1/2 ∧
      (b:ℝ) ≤ 2*dichotomyScore (m+1) b P * (m+1) * 2^(m+1) := by
  let y := 1/(2*((m:ℝ)+1))
  let P := (1-y)/2
  have e : y*(2*((m:ℝ)+1)) = 1 := one_div_mul_cancel (by positivity)
  have n : 0 < y := by unfold y; positivity
  have g : (m:ℝ)*y ≤ 1/2 := by linarith only [e,n]
  have l : y ≤ 1/2 := by linarith only [e,mul_nonneg (Nat.cast_nonneg m) n.le]
  have s : 1/2 ≤ (1-y)^m := by
    have t := one_add_mul_le_pow (by linarith only [l] : -2 ≤ -y) m
    rw [← sub_eq_add_neg] at t
    linarith only [t,g]
  refine ⟨P,by unfold P; linarith only [l],by unfold P; linarith only [n],?_⟩
  rw [dichotomyScore,Nat.add_sub_cancel,show 1-2*P = y by unfold P; ring,pow_succ]
  have t : P^m*2^m = (1-y)^m := by
    rw [← mul_pow,show P*2 = 1-y by unfold P; ring]
  calc
    (b:ℝ) ≤ (b:ℝ)*(2*(1-y)^m) := le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
    _ = _ := by
      conv_lhs => rw [← t,← one_mul ((b:ℝ)*_),← e]
      ring

theorem dichotomy_width {m b : ℕ} (hp : 0 < P) (kc : 1 ≤ K)
    (w : (b:ℝ) ≤ K*((m:ℝ)+1)*2^(m+1)) :
    dichotomyScore (m+1) b P ≤ 2*K := by
  rw [dichotomyScore,Nat.add_sub_cancel]
  have z := zero_le_one.trans kc
  rcases le_total (2*P) 1 with v|v
  · have f := dichotomy_pivot (by positivity : 0 < 2*P) (m+1)
    rw [Nat.cast_succ,Nat.add_sub_cancel,mul_pow] at f
    rw [pow_succ] at w
    linarith only [mul_le_mul_of_nonneg_right w
      (mul_nonneg (sub_nonneg.mpr v) (pow_nonneg hp.le m)),mul_le_mul_of_nonneg_left f z]
  exact (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr v))
    (pow_nonneg hp.le _)).trans (by positivity)

end FormalResearch.Discrete.Paths.Fan
