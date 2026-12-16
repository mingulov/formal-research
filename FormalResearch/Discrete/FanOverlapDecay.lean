import FormalResearch.Discrete.FanOverlapLetters

/-!
# Quantitative pressure from the two-row cover
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b t k n : ℕ} {P Q C K δ θ x m : ℝ}

theorem overlap_decay {z : ℝ} (n : 0 ≤ z) (l : 0 ≤ 1-z) (b : ℕ) :
    (1+(b:ℝ)*z)*(1-z)^b ≤ 1 := by
  have g := one_add_mul_le_pow (by linarith : -2 ≤ z) b
  refine (mul_le_mul_of_nonneg_right g (pow_nonneg l _)).trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg (by positivity) l) (by nlinarith only [sq_nonneg z])

theorem overlap_load (ht : 1 ≤ t) (ha : t ≤ a) (hc : 1 ≤ C)
    (hm : 0 < m) (cm : C*m ≤ 1/8) (p : 0 < Q) (l : Q ≤ 1) (w : m ≤ Q^t)
    (n : 0 ≤ 1-m^2*Q^a/(t*Q))
    (z : 1 ≤ C*(4*m+(1-m^2*Q^a/(t*Q))^b)) :
    (b:ℝ)*Q^(a-t) ≤ (2*C/m^3)*t := by
  have c : 0 < C := by linarith
  have nt : (0:ℝ) < t := by positivity
  let r := m^2*Q^a/(t*Q)
  have v : 0 ≤ r := by unfold r; positivity
  have u : 1 ≤ 2*C*(1-r)^b := by unfold r; linarith only [cm,z]
  have d : (b:ℝ)*r ≤ 2*C := by
    have g := mul_le_mul_of_nonneg_left u (show 0 ≤ 1+(b:ℝ)*r by positivity)
    linarith only [g,mul_le_mul_of_nonneg_left (overlap_decay v n b) c.le]
  have f : (b:ℝ)*(m^2*Q^a) ≤ 2*C*(t*Q) := by
    unfold r at d
    rw [← mul_div_assoc] at d
    exact (div_le_iff₀ (by positivity)).mp d
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  calc
    _ = ((b:ℝ)*m^2*Q^(a-t))*m := by ring
    _ ≤ ((b:ℝ)*m^2*Q^(a-t))*Q^t := mul_le_mul_of_nonneg_left w (by positivity)
    _ = (b:ℝ)*(m^2*Q^a) := by rw [mul_assoc,← pow_add,Nat.sub_add_cancel ha,mul_assoc]
    _ ≤ 2*C*t := f.trans (by rw [← mul_assoc]; exact mul_le_of_le_one_right (by positivity) l)

end FormalResearch.Discrete.Paths.Fan
