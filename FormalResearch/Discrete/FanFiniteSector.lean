import FormalResearch.Discrete.FanFiniteIntegrate

/-!
# The limiting density and a one-sided perturbation
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {t : ℝ}

def finiteBound (d : ℕ) (t : ℝ) := (1/(1+t))^d*t^(d-1)

theorem finite_bound_eq (hd : 1 ≤ d) (ht : 1 < t) :
    finiteBound d t = (1/(1+t))*(1-1/(1+t))^(d-1) := by
  have e : 1-1/(1+t) = (1/(1+t))*t := by field_simp; ring
  rw [e,mul_pow,← mul_assoc,← pow_succ',Nat.sub_add_cancel hd]
  rfl

theorem finite_sector (c : 0 ≤ C) (ht : 1 < t) :
    ∃ δ P : ℝ, 0 < δ ∧ C*δ ≤ 1/8 ∧ 1/(1+t) < P ∧ P < 1 ∧
      t*P ≤ 1 ∧ P+t*P-1 = δ*P := by
  obtain ⟨n,l,k,_⟩ := overlap_margin C
  let δ := min (overlapMargin C) ((t-1)/2)
  have y : 0 < δ := lt_min n (by linarith)
  have z : δ ≤ 1/16 := (min_le_left _ _).trans l
  have a : 1 < 1+t-δ := by linarith
  have b : 0 < 1+t-δ := by linarith
  refine ⟨δ,1/(1+t-δ),y,(mul_le_mul_of_nonneg_left (min_le_left _ _) c).trans k,
    one_div_lt_one_div_of_lt b (by linarith),(div_lt_one b).mpr a,?_,?_⟩
  · rw [← mul_div_assoc,div_le_one b]; linarith
  have w := one_div_mul_cancel (show 1+t-δ ≠ 0 by linarith)
  linarith only [w]

theorem finite_bound_lt (hd : 1 ≤ d) (ht : 1 < t)
    (np : 0 < P) (pl : P < 1) (v : t*P ≤ 1) :
    P^d*t^(d-1) < 1 := by
  rw [show P^d = P*P^(d-1) by rw [← pow_succ',Nat.sub_add_cancel hd],
    mul_assoc,← mul_pow,mul_comm P t]
  exact (mul_le_of_le_one_right np.le (pow_le_one₀ (by positivity) v)).trans_lt pl

end FormalResearch.Discrete.Paths.Fan
