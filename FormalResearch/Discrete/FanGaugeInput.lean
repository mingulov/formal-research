import FormalResearch.Discrete.FanGaugeCover

/-!
# Exact priors and the exponential remainder
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {q : Law V} {H : V → Prop} {x y z s u t w ε : ℝ} {m M : ℕ}

theorem gauge_inputs (f : 1 ≤ d) (n : 1 ≤ s) (c : C = s^d) (p : 0 < u) (v : u ≤ 1) :
    ∃ β ε D : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ 0 < ε ∧ ε ≤ 1/8 ∧ 0 < D ∧ D ≤ 1/8 ∧
      (1-β)*(1/2-D)+β*(1/2+D+ε) = 1/2 ∧
      C*(β/u)^d ≤ 1/4 ∧ C*(2*ε) = 1/4 ∧ u ≤ 32*C*s*D := by
  have t := zero_lt_one.trans_le n
  have a : 1 ≤ C := by rw [c];exact one_le_pow₀ n
  have k := zero_lt_one.trans_le a
  let β := u/(4*s)
  let ε := 1/(8*C)
  let D := β*ε/(1-2*β)
  have j : 0 < β := by unfold β;positivity
  have w : β ≤ 1/4 := by
    unfold β
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [v,n]
  have h : 0 < ε := by unfold ε;positivity
  have l : ε ≤ 1/8 := one_div_le_one_div_of_le (by norm_num) (by linarith only [a])
  have o : 0 < 1-2*β := by linarith only [w]
  have m : 0 < D := div_pos (mul_pos j h) o
  have z : D*(1-2*β)=β*ε := div_mul_cancel₀ _ o.ne'
  have b : D ≤ 1/8 := by
    unfold D
    rw [div_le_iff₀ o]
    linarith only [w,mul_le_mul w l h.le (by norm_num)]
  refine ⟨β,ε,D,j.le,by linarith only [w],h,l,m,b,by linarith only [z],?_,?_,?_⟩
  · rw [c,← mul_pow,show s*(β/u)=1/4 by unfold β;field_simp]
    simpa using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) f
  · unfold ε
    field_simp
    norm_num
  rw [← show 32*C*s*(β*ε) = u by unfold β ε;field_simp;norm_num]
  exact mul_le_mul_of_nonneg_left (by linarith only [z,mul_pos j m]) (by positivity)

theorem gauge_logarithm (l : D ≤ 1/8) (c : 1 ≤ C)
    (f : 1/2 ≤ C*(1-2*D)^b) :
    2*b*D ≤ 1+log C := by
  have cp := zero_lt_one.trans_le c
  have t : 1-2*D ≤ exp (-(2*D)) := by linarith only [add_one_le_exp (-(2*D))]
  have q := f.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith only [l]) t _) cp.le)
  rw [← exp_nat_mul,show (b:ℝ)* -(2*D) = -(2*b*D) by ring,exp_neg,← div_eq_mul_inv,
    le_div_iff₀ (exp_pos _)] at q
  have k : exp (2*(b:ℝ)*D) ≤ exp (1+log C) := by
    rw [exp_add,exp_log cp]
    linarith only [q,mul_le_mul_of_nonneg_right (add_one_le_exp 1) cp.le]
  exact exp_le_exp.mp k

end FormalResearch.Discrete.Paths.Fan
