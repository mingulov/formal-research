import FormalResearch.Discrete.FanDriftRounded

/-!
# The iterated logarithm cannot be omitted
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

/-- At exactly floor(log_y b), neither adjacent scale suffices.
In particular the iterated logarithm in the numerator is necessary. -/
theorem drift_critical (v : 2 ≤ a) (o : Bool)
    (p : 1 < y) (n : y < 2) (e : y^a=cliffBase a y) :
    Tendsto (fun b : ℕ => driftValue a y o b / ((b:ℝ)/(log b)^2)^a)
      atTop atTop ∧
    Tendsto (fun b : ℕ => driftValue a y o b / ((b:ℝ)/log b)^a)
      atTop (𝓝 0) := by
  obtain ⟨K,u,h⟩ := drift_nominal v o p n e
  have ap : a≠0 := by omega
  have k := zero_lt_one.trans_le u
  have l : Tendsto (fun b : ℕ => log (b:ℝ)) atTop atTop := cliff_log tendsto_id
  have t := tendsto_log_atTop.comp l
  have g := ((tendsto_pow_atTop ap).comp t).atTop_div_const k
  constructor
  · refine tendsto_atTop_mono' atTop ?_ g
    filter_upwards [h,l.eventually_gt_atTop 0,eventually_gt_atTop 0] with b z m i
    dsimp only [Function.comp_apply]
    rw [le_div_iff₀ (by positivity),div_mul_eq_mul_div,mul_comm ((log (log (b:ℝ)))^a)]
    exact z.1
  have s := ((isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp l).pow a).const_mul K
  rw [zero_pow ap,mul_zero] at s
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds s ?_ ?_
  · filter_upwards [h,l.eventually_gt_atTop 0,t.eventually_gt_atTop 0] with b z m i
    exact div_nonneg (le_trans (by positivity) z.1) (by positivity)
  filter_upwards [h,l.eventually_gt_atTop 0,eventually_gt_atTop 0] with b z m i
  simp only [Function.comp_apply,id_eq]
  rw [div_le_iff₀ (by positivity),mul_assoc,← mul_pow,mul_comm _ ((b:ℝ)/log b)]
  rw [show (b:ℝ)/log b*(log (log b)/log b)=b/(log b)^2*log (log b) by field_simp,
    mul_pow]
  exact z.2

end FormalResearch.Discrete.Paths.Fan
