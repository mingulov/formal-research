import FormalResearch.Discrete.FanPermitExact

/-!
# The exact exponential separation has leading constant e/8
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

theorem permit_limit_base :
    Tendsto (fun a : ℕ => (1-1/(a:ℝ))^(a-1)) atTop (𝓝 (exp (-1))) := by
  have u : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have v : Tendsto (fun n : ℕ => -1+1/(n:ℝ)) atTop (𝓝 (-1)) := by
    simpa [one_div] using u.inv_tendsto_atTop.const_add (-1)
  have t : Tendsto (fun n : ℕ => ((n:ℝ)-1)*log (1-1/(n:ℝ))) atTop (𝓝 (-1)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds v ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have h : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
      have z := sub_pos.mpr ((div_lt_one (by positivity : (0:ℝ) < n)).mpr h)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos z) (sub_nonneg.mpr h.le))
      have l : 0 < (n:ℝ)-1 := by linarith
      exact le_of_eq (by field_simp; ring)
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have h : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
      have z := sub_pos.mpr ((div_lt_one (by positivity : (0:ℝ) < n)).mpr h)
      refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos z) (sub_nonneg.mpr h.le)).trans_eq ?_
      field_simp
      ring
  refine (Real.continuous_exp.continuousAt.tendsto.comp t).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have z := sub_pos.mpr ((div_lt_one (by positivity : (0:ℝ) < n)).mpr h)
  dsimp only [Function.comp_apply]
  rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub (by omega : 1 ≤ n),exp_nat_mul]
  simpa using congrArg (fun y : ℝ => y^(n-1)) (exp_log z)

theorem permit_scale (ha : 3 ≤ a) {q : Law Bool} (h : permitTuned a q P) :
    permitCost a P / ((a:ℝ)*2^a) = (P*(2-1/(a:ℝ))/16) / (1-1/(a:ℝ))^(a-1) := by
  obtain ⟨hp,_,_,n,_⟩ := permit_tuned_interval (by omega) h
  have ap : (0:ℝ) < a := by positivity
  have w : P^(a-1) = 1/2 := by
    apply mul_right_cancel₀ hp.ne'
    rw [← pow_succ,Nat.sub_add_cancel (show 1 ≤ a by omega),h.2.2]
    ring
  rw [permitCost,permitTax,mul_pow,h.2.2,div_pow,w]
  field_simp
  ring

theorem permit_limit (u : ℕ → ℝ) (h : ∀ a, 3 ≤ a → ∃ q, permitTuned a q (u a)) :
    Tendsto (fun a : ℕ => permitCost a (u a) / ((a:ℝ)*2^a)) atTop (𝓝 (exp 1 / 8)) := by
  have t : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have v (r : ℝ) : Tendsto (fun n : ℕ => r-1/(n:ℝ)) atTop (𝓝 r) := by
    simpa [one_div] using t.inv_tendsto_atTop.const_sub r
  have w : Tendsto u atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (v 1) tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 3] with a ha
      obtain ⟨q,b⟩ := h a ha
      exact (permit_tuned_interval (by omega) b).2.2.2.2
    · filter_upwards [eventually_ge_atTop 3] with a ha
      obtain ⟨q,b⟩ := h a ha
      have z : u a ≤ q.p true := (permit_tuned_interval (by omega) b).2.2.1
      exact z.trans (by rw [← Law.mass_single]; exact q.mass_one _)
  have g := ((w.mul (v 2)).div_const 16).div permit_limit_base (exp_pos _).ne'
  rw [show (1:ℝ)*2/16/exp (-1) = exp 1 / 8 by rw [exp_neg,div_inv_eq_mul]; ring] at g
  refine g.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with a ha
  obtain ⟨q,b⟩ := h a ha
  exact (permit_scale ha b).symm

end FormalResearch.Discrete.Paths.Fan
