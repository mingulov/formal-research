import FormalResearch.Discrete.FanHingePeak

/-!
# Crossing from an exponential shape to a power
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

theorem hinge_shape (v : 2 ≤ a) (p : 0 < y) (k : 1 ≤ d) (l : q^2 ≤ d)
    (j : γ=hingeGamma a y) :
    0 < hingeShape a γ q ∧
      hingeShape a γ q ≤ 2^a*exp (γ*q) ∧
      hingeShape a γ q ≤ 2^a*(d:ℝ)^a ∧
      -((a:ℝ)*|q|) ≤ log (hingeShape a γ q) := by
  have n : (1:ℝ) ≤ d := by exact_mod_cast k
  subst γ
  obtain ⟨_,i,t,z⟩ := hinge_gamma v p
  unfold hingeShape
  have two : 1 ≤ (2:ℝ)^a := one_le_pow₀ (by norm_num)
  rcases le_or_gt q 0 with h|h
  · rw [if_pos h,log_exp,abs_of_nonpos h]
    have x := mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans i) h
    exact ⟨exp_pos _,le_mul_of_one_le_left (exp_pos _).le two,
      (exp_le_one_iff.mpr x).trans (one_le_mul_of_one_le_of_one_le two (one_le_pow₀ n)),
      by linarith only [mul_le_mul_of_nonpos_right t h]⟩
  rw [if_neg h.not_ge]
  have b : 1+q ≤ 2*exp (q/2) := by linarith only [add_one_le_exp (q/2)]
  have c := pow_le_pow_left₀ (by positivity : 0 ≤ 1+q) b a
  rw [mul_pow,← exp_nat_mul] at c
  have r : 1+q ≤ 2*d := by nlinarith only [n,l]
  refine ⟨by positivity,c.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)),
    by rw [← mul_pow];exact pow_le_pow_left₀ (by positivity) r _,
    le_trans (neg_nonpos.mpr (by positivity)) (log_nonneg (one_le_pow₀
      (le_add_of_nonneg_right h.le)))⟩
  linarith only [mul_le_mul_of_nonneg_right z h.le]

end FormalResearch.Discrete.Paths.Fan
