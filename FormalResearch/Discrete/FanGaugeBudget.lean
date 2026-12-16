import FormalResearch.Discrete.FanGaugePay

/-!
# A uniform envelope and the far-from-half case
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

variable {v y' : V}

/-- A common (deliberately coarse) envelope. It is independent of
both widths and of the copy count. -/
def gaugeBudget (K C : ℝ) := exp (4*K)*(256*K*C)*(16*K)

theorem gauge_budget (l : 1 ≤ K) (c : 1 ≤ C) :
    768 ≤ gaugeBudget K C ∧ exp 1*C ≤ gaugeBudget K C ∧ C ≤ gaugeBudget K C := by
  have j : 1 ≤ exp 1 := spread_exp (by norm_num)
  have t := mul_le_mul_of_nonneg_right j (zero_le_one.trans c)
  rw [one_mul] at t
  have n := mul_le_mul_of_nonneg_right l (zero_le_one.trans c)
  have r := mul_le_mul_of_nonneg_right l (zero_le_one.trans l)
  have o := mul_le_mul_of_nonneg_right r (zero_le_one.trans c)
  have b : 4096*(exp 1*C) ≤ gaugeBudget K C := by
    unfold gaugeBudget
    have g := exp_le_exp.mpr (show 1 ≤ 4*K by linarith only [l])
    have u : 0 < K := zero_lt_one.trans_le l
    have h : 0 < C := zero_lt_one.trans_le c
    linarith only [mul_le_mul_of_nonneg_right g (show 0 ≤ K*K*C by positivity),
      mul_le_mul_of_nonneg_left o (exp_pos 1).le,mul_le_mul_of_nonneg_left n (exp_pos 1).le]
  exact ⟨by linarith only [b,t,c],by linarith only [b,t,c],by linarith only [b,t,c]⟩

theorem gauge_half (a : ℕ) : (a:ℝ)*(1/2)^a ≤ 1 := by
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_le_one (by positivity)]
  exact_mod_cast (Nat.lt_two_pow_self (n:=a)).le

theorem gauge_far (b : ℕ) (n : 1 ≤ s) (c : 1 ≤ C)
    (h : (b:ℝ)*(1/2)^a ≤ 4*C*s*(1+log C)) (l : 1+log C < 24*b*δ) :
    0 < δ ∧ (1/2)^b ≤ 24*δ ∧ gaugeCut a b s ≤ 96*C*δ := by
  have k : 1 ≤ 1+log C := le_add_of_nonneg_right (log_nonneg c)
  have g := zero_lt_one.trans_le (k.trans l.le)
  have u := pos_of_mul_pos_right g (by positivity)
  have q : (0:ℝ) < b := by
    have z := pos_of_mul_pos_left g u.le
    exact pos_of_mul_pos_right z (by norm_num)
  have f : (1/2:ℝ)^b ≤ 24*δ := by
    apply le_of_mul_le_mul_left _ q
    linarith only [gauge_half b,k,l]
  refine ⟨u,f,max_le ?_ ?_⟩
  · rw [div_le_iff₀ (zero_lt_one.trans_le n)]
    apply le_of_mul_le_mul_left _ q
    have v := mul_nonneg (zero_le_one.trans c) (zero_le_one.trans n)
    linarith only [h,mul_le_mul_of_nonneg_left l.le v]
  linarith only [f,mul_le_mul_of_nonneg_right c u.le,u]

end FormalResearch.Discrete.Paths.Fan
