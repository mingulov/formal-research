import FormalResearch.Discrete.FanDriftSetup

/-!
# Comparing rounded copy counts with log width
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

theorem drift_copies (p : 1 < y) (v : 1 ≤ K) (l : 1 ≤ log x) (n : 1 ≤ x)
    (h : |d*log y-(x+ν*log x)| ≤ K)
    (t : (2*(K+|ν|))*(log x)^2 ≤ x) :
    1 ≤ d ∧ x ≤ 2*d*log y ∧ d*log y ≤ 2*x := by
  have i := log_pos p
  obtain ⟨b,c⟩ := abs_le.mp h
  have a : 1 ≤ (log x)^2 := one_le_pow₀ l
  have j : log x ≤ (log x)^2 := by nlinarith only [l]
  have u := mul_le_mul_of_nonneg_left j (abs_nonneg ν)
  have k := mul_le_mul_of_nonneg_left a (zero_le_one.trans v)
  have e := mul_le_mul_of_nonneg_right (neg_le_abs ν) (zero_le_one.trans l)
  have f := mul_le_mul_of_nonneg_right (le_abs_self ν) (zero_le_one.trans l)
  have g : x ≤ 2*d*log y := by linarith only [t,b,u,k,e]
  refine ⟨?_,g,by linarith only [t,c,u,k,f,n]⟩
  by_contra! r
  have o : d=0 := by omega
  rw [o] at g
  norm_num at g
  linarith only [n,g]

theorem drift_copy_log (p : 1 < y) (n : 1 ≤ x) (k : 1 ≤ d)
    (l : x ≤ 2*d*log y) (r : d*log y ≤ 2*x) :
    |log d-log x| ≤ 1+|log (log y)| := by
  have i := log_pos p
  have m := zero_lt_one.trans_le n
  have j : (0:ℝ)<d := by exact_mod_cast k
  have u := log_le_log m l
  have v := log_le_log (mul_pos j i) r
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  rw [log_mul (by positivity) i.ne',log_mul (by norm_num) j.ne'] at u
  rw [log_mul j.ne' i.ne',log_mul (by norm_num) m.ne'] at v
  exact abs_le.mpr ⟨by linarith only [u,h,le_abs_self (log (log y))],
    by linarith only [v,h,neg_le_abs (log (log y))]⟩

end FormalResearch.Discrete.Paths.Fan
