import FormalResearch.Discrete.FanFiniteSmall

/-!
# Strict decay past the density switch, including the stationary endpoint
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {t x η B : ℝ}

theorem finite_decay (hd : 2 ≤ d) (q : 0 < Q) (qd : 1 ≤ (d:ℝ)*Q)
    (p : Q < P) (pl : P ≤ 1) :
    P*(1-P)^(d-1) < Q*(1-Q)^(d-1) := by
  have y : 0 < 1-Q := by linarith
  rcases pl.eq_or_lt with e|e
  · rw [e,sub_self,zero_pow (show d-1 ≠ 0 by omega),mul_zero]
    positivity
  have h := sub_pos.mpr e
  have a := strict_power_tangent hd h y.le (by linarith only [p])
  rw [show (1-Q)^d = (1-Q)^(d-1)*(1-Q) by rw [← pow_succ,Nat.sub_add_cancel (by omega)],
    show (1-P)^d = (1-P)^(d-1)*(1-P) by rw [← pow_succ,Nat.sub_add_cancel (by omega)]] at a
  have k := mul_nonneg (mul_nonneg (sub_nonneg.mpr p.le) (sub_nonneg.mpr qd))
    (pow_nonneg h.le (d-1))
  apply lt_of_mul_lt_mul_left _ y.le
  linarith only [k,mul_lt_mul_of_pos_left a q]

theorem finite_switch (hd : 2 ≤ d) (ht : 1 < t) (lt : 1+t ≤ d)
    (p : 1/(1+t) < P) (pl : P ≤ 1) :
    P*(1-P)^(d-1) < finiteBound d t := by
  rw [finite_bound_eq (by omega) ht]
  apply finite_decay hd (by positivity) _ p pl
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < 1+t)]
  linarith only [lt]

theorem finite_room (z : x^d*B < 1) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/8 ∧ x^d*(B+((d-1:ℕ):ℝ)*η) ≤ 1 := by
  have t : Tendsto (fun η : ℝ => x^d*(B+((d-1:ℕ):ℝ)*η)) (𝓝[>] (0:ℝ))
      (𝓝 (x^d*B)) := by
    have h : Continuous (fun η : ℝ => x^d*(B+((d-1:ℕ):ℝ)*η)) := by fun_prop
    simpa using h.continuousWithinAt (x:=0) (s:=Set.Ioi 0) |>.tendsto
  have a : ∀ᶠ y : ℝ in 𝓝[>] (0:ℝ), y ≤ 1/8 :=
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (by norm_num))
  have r : ∀ᶠ y : ℝ in 𝓝[>] (0:ℝ), 0 < y := self_mem_nhdsWithin
  exact (r.and (a.and (t.eventually (ge_mem_nhds z)))).exists

end FormalResearch.Discrete.Paths.Fan
