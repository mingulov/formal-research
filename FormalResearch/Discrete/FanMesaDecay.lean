import FormalResearch.Discrete.FanMesaExcess

/-!
# Exponential decay away from the reference scale
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {m : ℕ} {u t s x y z g H B T N R Z F : ℝ}

theorem mesa_decay (p : 0 < g) (q : g ≤ 1) (e : s=d*g) :
    exp (s/4)*exp (s/4) ≤ (1+g)^d := by
  have l := log_le_sub_one_of_pos (by positivity : 0 < (1+g)⁻¹)
  rw [log_inv] at l
  have h : g/2 ≤ log (1+g) := by
    have h := mul_le_mul_of_nonneg_right l (by positivity : 0 ≤ 1+g)
    rw [sub_mul,inv_mul_cancel₀ (by positivity)] at h
    have k := mul_le_mul_of_nonneg_right q
      (log_nonneg (le_add_of_nonneg_right p.le : 1 ≤ 1+g))
    linarith only [h,k]
  rw [← exp_add,← exp_log (show 0 < (1+g)^d by positivity),exp_le_exp,log_pow]
  linarith only [e,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) d)]

theorem mesa_tail (v : 2 ≤ a)
    (p : 0 < g) (q : g ≤ 1) (e : s=d*g)
    (b : 0 < B) (n : 1 ≤ H) (w : 4*H ≤ s)
    (l : T ≤ B^a*exp H) (f : C*(1+g)^d ≤ (1+s)*T) :
    C ≤ 4^a*(B*H)^a := by
  have j : 1+s ≤ 4*exp (s/4) := by linarith only [add_one_le_exp (s/4)]
  have k := l.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith only [w] : H ≤ s/4)) (pow_pos b a).le)
  have h := mul_le_mul k j (by linarith only [w,n] : 0 ≤ 1+s) (by positivity)
  have t : C ≤ 4*B^a := by
    apply le_of_mul_le_mul_right _ (show 0 < (1+g)^d by positivity)
    linarith only [f,h,mul_le_mul_of_nonneg_left (mesa_decay p q e)
      (by positivity : 0 ≤ 4*B^a)]
  exact t.trans (mul_le_mul (by simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (show 1 ≤ a by omega)))
    (pow_le_pow_left₀ b.le (le_mul_of_one_le_right b.le n) a)
    (pow_pos b a).le (by positivity))

theorem mesa_controls (v : 2 ≤ a)
    (p : 0 < g) (q : g ≤ 1) (e : s=d*g)
    (b : 0 < B) (n : 1 ≤ H) (l : T ≤ B^a*exp H)
    (o : 0 ≤ T) (h : C ≤ (B*s)^a)
    (f : C*(1+g)^d ≤ (1+s)*T) :
    C ≤ T ∧ C ≤ 4^a*(B*H)^a := by
  constructor
  · have k := one_add_mul_le_pow (by linarith only [p] : -2 ≤ g) d
    rw [← e] at k
    exact le_of_mul_le_mul_right
      (f.trans (by rw [mul_comm T];exact mul_le_mul_of_nonneg_right k o))
      (by positivity)
  rcases le_total s (4*H) with j|j
  · rw [← mul_pow]
    have sp : 0 ≤ s := by rw [e];positivity
    exact h.trans (pow_le_pow_left₀ (mul_nonneg b.le sp)
      (by linarith only [mul_le_mul_of_nonneg_left j b.le]) a)
  exact mesa_tail v p q e b n j l f

end FormalResearch.Discrete.Paths.Fan
