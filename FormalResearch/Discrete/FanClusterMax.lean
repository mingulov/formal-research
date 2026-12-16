import FormalResearch.Discrete.FanClusterNecessary

/-!
# Sharp scalar estimate for a restricted earlier sector
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
/-- Weighted product maximum, from the degree-d tangent at h. -/
theorem cluster_max {B : ℝ} (hd : 2 ≤ d) (hp : 0 ≤ P) (hh : 0 ≤ h)
    (b : P+h ≤ B) : P*h^(d-1) ≤ B^d*clusterBound d := by
  have d₁ : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have nd : (0:ℝ) < d := by linarith
  have nb : 0 ≤ B := by linarith only [hp,hh,b]
  let z := B*(1-1/d)
  have nz : 0 ≤ z := mul_nonneg nb (by linarith only [(cluster_density_pos hd).2])
  have e : (d:ℝ)*z = ((d:ℝ)-1)*B := by unfold z; field_simp
  have f : z^d = ((d:ℝ)-1)*(B^d*clusterBound d) := by
    unfold z clusterBound
    rw [mul_pow,show (1-1/(d:ℝ))^d = (1-1/(d:ℝ))^(d-1)*(1-1/(d:ℝ)) by
      rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    field_simp
  have t := tangent hh nz d
  rw [f,show h^d = h^(d-1)*h by rw [← pow_succ,Nat.sub_add_cancel (by omega)]] at t
  apply le_of_mul_le_mul_left _ (sub_pos.mpr d₁)
  have k := mul_le_mul_of_nonneg_right b (mul_nonneg (sub_nonneg.mpr d₁.le) (pow_nonneg hh (d-1)))
  linarith only [k,t,congrArg (fun y => y*h^(d-1)) e]

/-- Budget slack in the base absorbs a small increase in P+h. -/
theorem cluster_room {x : ℝ}
    (z : x^d*clusterBound d < 1) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/8 ∧ x^d*((1+η)^d*clusterBound d) ≤ 1 := by
  have t : Tendsto (fun η : ℝ => x^d*((1+η)^d*clusterBound d)) (𝓝[>] (0:ℝ))
      (𝓝 (x^d*clusterBound d)) := by
    have h : Continuous (fun η : ℝ => x^d*((1+η)^d*clusterBound d)) := by fun_prop
    simpa using h.continuousWithinAt (x:=0) (s:=Set.Ioi 0) |>.tendsto
  have a : ∀ᶠ y : ℝ in 𝓝[>] (0:ℝ), y ≤ 1/8 :=
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (by norm_num))
  have r : ∀ᶠ y : ℝ in 𝓝[>] (0:ℝ), 0 < y := self_mem_nhdsWithin
  exact (r.and (a.and (t.eventually (ge_mem_nhds z)))).exists

end FormalResearch.Discrete.Paths.Fan
