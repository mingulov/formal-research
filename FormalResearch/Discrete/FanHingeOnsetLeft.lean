import FormalResearch.Discrete.FanHingeOnset

/-!
# Keeping the four lower terms simultaneously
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

def hingeLoss (a : ℕ) := 2*exp 2/(1/2)^a

theorem hinge_loss (a : ℕ) :
    1 ≤ exp 2 ∧ exp 2 ≤ hingeLoss a := by
  have p : 0 < (1/2:ℝ)^a := by positivity
  refine ⟨one_le_exp (by norm_num),?_⟩
  rw [hingeLoss,le_div_iff₀ p]
  exact le_trans (mul_le_of_le_one_right (exp_pos _).le
    (pow_le_one₀ (by norm_num) (by norm_num))) (by linarith only [exp_pos 2])

theorem hinge_price (v : 2 ≤ a) (p : 0 < B)
    (g : q=d*log 2-log B) (l : q^2 ≤ d) (n : 0 ≤ q)
    (i : 1 ≤ B) (h : 1 ≤ H) (j : B ≤ L)
    (r : B*exp ((1/2)^a*q) ≤ T) :
    B*exp ((1/2)^a*q) ≤ hingeLoss a * mesaCap a d L B T H := by
  obtain ⟨a0,a1⟩ := hinge_loss a
  have a2 := a0.trans a1
  have a3 := zero_lt_one.trans_le a2
  have x : (1/2:ℝ)^a*q ≤ q := mul_le_of_le_one_left n (pow_le_one₀ (by norm_num) (by norm_num))
  have b0 : B*exp ((1/2)^a*q) ≤ (2:ℝ)^d := by
    rw [hinge_center p (by norm_num : (0:ℝ)<2) g]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr x) p.le
  have d0 : 1/2 ≤ log 2 := by
    have t := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
    rw [log_inv] at t
    linarith only [t]
  have d1 : (1/2:ℝ)^a*q ≤ 2+log B := by
    linarith only [x,l,g,sq_nonneg (q-2),
      mul_le_mul_of_nonneg_left d0 (Nat.cast_nonneg (α:=ℝ) d)]
  have d2 := mul_le_mul_of_nonneg_left (exp_le_exp.mpr d1) p.le
  rw [exp_add,exp_log p] at d2
  have i' := pow_le_pow_right₀ i v
  have d3 : B*exp ((1/2)^a*q) ≤ hingeLoss a*B^a := by
    rw [mul_left_comm,← sq] at d2
    exact d2.trans (mul_le_mul a1 i' (by positivity) a3.le)
  rw [← div_le_iff₀' a3]
  have b' := (div_le_iff₀' a3).mpr d3
  refine le_min (b'.trans (pow_le_pow_left₀ p.le j _)) (le_min ?_ (le_min ?_ ?_))
  · exact (div_le_iff₀' a3).mpr (b0.trans (le_mul_of_one_le_left (by positivity) a2))
  · exact (div_le_iff₀' a3).mpr (r.trans (le_mul_of_one_le_left (le_trans (by positivity) r) a2))
  exact b'.trans (pow_le_pow_left₀ p.le (le_mul_of_one_le_right p.le h) _)

end FormalResearch.Discrete.Paths.Fan
