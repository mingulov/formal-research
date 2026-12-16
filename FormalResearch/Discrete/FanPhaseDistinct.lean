import FormalResearch.Discrete.FanPhaseWeight

/-!
# Distinct labels pay for the price of every additional index
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {t : ℝ} {m : ℕ} [NeZero m]

theorem phase_one (hk : 1 ≤ k) (l : k ≤ 1) :
    (h/P)^0*(γ^0)^k ≤ (m:ℝ)*(1/(m:ℝ))^k := by
  have a : (m:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  rw [le_antisymm l hk,pow_zero,pow_zero,one_pow,mul_one,pow_one,
    mul_one_div,div_self a]

theorem phase_many (hp : 0 < P) (n : 0 ≤ h) (g : 0 ≤ γ)
    (ht : 1 < t) (gt : γ*t ≤ 1) (f : h*γ^2*t ≤ P)
    (y : (m:ℝ) ≤ t^a) (k₂ : 2 ≤ k) :
    (h/P)^a*(γ^a)^k ≤ (m:ℝ)*(1/(m:ℝ))^k := by
  have u : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have b : h*γ^k*t^(k-1) ≤ P := by
    have e : h*γ^k*t^(k-1) = h*γ^2*t * (γ*t)^(k-2) := by
      rw [mul_pow,show γ^k = γ^2*γ^(k-2) by rw [← pow_add,Nat.add_sub_of_le k₂],
        show t^(k-1) = t*t^(k-2) by rw [← pow_succ',show k-2+1 = k-1 by omega]]
      ring
    rw [e]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) gt)).trans f
  have d : h/P*γ^k*t^(k-1) ≤ 1 := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_one hp]
    exact b
  have z := pow_le_one₀ (by positivity : 0 ≤ h/P*γ^k*t^(k-1)) d (n:=a)
  rw [mul_pow,mul_pow,← pow_mul,Nat.mul_comm k a,pow_mul,← pow_mul t (k-1) a,
    Nat.mul_comm (k-1) a,pow_mul] at z
  have e : (m:ℝ)*(1/(m:ℝ))^k = 1/(m:ℝ)^(k-1) := by
    rw [div_pow,one_pow,show (m:ℝ)^k = (m:ℝ)*(m:ℝ)^(k-1) by
      rw [← pow_succ',Nat.sub_add_cancel (by omega)]]
    field_simp
  rw [e,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u.le y (k-1))
    (by positivity)).trans z

end FormalResearch.Discrete.Paths.Fan
