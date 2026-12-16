import FormalResearch.Discrete.FanDriftOnsetExact

/-!
# A global Lipschitz estimate for the log of the crossing law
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

theorem drift_slope (v : 2 ≤ a) (p : 0 < y)
    (j : γ=hingeGamma a y) (k : x ≤ z) :
    log (hingeShape a γ x) ≤ log (hingeShape a γ z) ∧
    log (hingeShape a γ z) - log (hingeShape a γ x) ≤ a*(z-x) := by
  subst γ
  obtain ⟨_,i,t,_⟩ := hinge_gamma v p
  have r := zero_le_one.trans i
  unfold hingeShape
  rcases le_or_gt z 0 with b|b
  · rw [if_pos b,if_pos (k.trans b),log_exp,log_exp]
    exact ⟨mul_le_mul_of_nonneg_left k r,by
      linarith only [mul_le_mul_of_nonneg_right t (sub_nonneg.mpr k)]⟩
  rw [if_neg b.not_ge,log_pow]
  rcases le_or_gt x 0 with c|c
  · rw [if_pos c,log_exp]
    have f := log_le_sub_one_of_pos (by positivity : 0 < 1+z)
    exact ⟨le_trans (mul_nonpos_of_nonneg_of_nonpos r c) (mul_nonneg (Nat.cast_nonneg _)
      (log_nonneg (le_add_of_nonneg_right b.le))),by
      linarith only [mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α:=ℝ) a),
        mul_le_mul_of_nonpos_right t c]⟩
  rw [if_neg c.not_ge,log_pow]
  have n := log_le_sub_one_of_pos (by positivity : 0 < (1+z)/(1+x))
  rw [log_div (by positivity) (by positivity)] at n
  have l : (1+z)/(1+x) ≤ 1+(z-x) := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right k c.le]
  exact ⟨mul_le_mul_of_nonneg_left (log_le_log (by positivity) (add_le_add le_rfl k))
      (Nat.cast_nonneg _),
    by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (by linarith only [n,l]) (Nat.cast_nonneg _)⟩

theorem drift_lipschitz (v : 2 ≤ a) (p : 0 < y)
    (j : γ=hingeGamma a y) (k : |x-z| ≤ C) :
    |log (hingeShape a γ x)-log (hingeShape a γ z)| ≤ a*C := by
  obtain ⟨l,r⟩ := abs_le.mp k
  have f := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) a)
  have g := mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) a)
  rcases le_total x z with h|h
  · obtain ⟨i,n⟩ := drift_slope v p j h
    rw [abs_of_nonpos (sub_nonpos.mpr i)]
    linarith only [f,n]
  obtain ⟨i,n⟩ := drift_slope v p j h
  rw [abs_of_nonneg (sub_nonneg.mpr i)]
  exact n.trans g

end FormalResearch.Discrete.Paths.Fan
