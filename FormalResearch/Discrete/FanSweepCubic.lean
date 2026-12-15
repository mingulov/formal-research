import FormalResearch.Discrete.FanSweepDrift

/-!
# Cubic starts: a nonvanishing relative discrepancy

The exact one-step classification applies; the naive exponential
underestimates the rate of decay by the factor exp(x).
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {N : ℕ → ℝ} {E : ℕ → ℕ} {x a b : ℝ}
variable {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, Nontrivial (V i)] {D K : ℕ → ℕ}

theorem sweep_cubic_load (l : Tendsto N atTop atTop) (g : ∀ᶠ i in atTop, 0 < E i)
    (p : 0 < x) (w : Tendsto (fun i => (E i:ℝ)/N i^3) atTop (𝓝 x)) :
    Tendsto (fun i => tailLoad (N i) (E i)) atTop (𝓝 0) ∧
    ∀ᶠ i in atTop, 2 ≤ E i ∧ sliceRoom (N i) (E i) := by
  have b : Tendsto (fun i => log (N i)/N i) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp l
  have u : Tendsto (fun i => sweepScale (N i) (E i)) atTop (𝓝 0) := by
    have h := b.div w p.ne'
    rw [zero_div] at h
    apply h.congr'
    filter_upwards [l.eventually_gt_atTop 0,g] with i n e
    rw [Pi.div_apply,sweepScale,sweepRate]
    field_simp
  have v := w.sub b
  rw [sub_zero] at v
  have f := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (v.pos_mul_atTop p l))
  have j : Tendsto (fun i => N i*widthQ (N i)^E i) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds f
    · filter_upwards [l.eventually_ge_atTop 2] with i n
      exact mul_nonneg (by linarith) (pow_pos (width_log n).1 _).le
    filter_upwards [l.eventually_ge_atTop 2,g] with i n e
    have t : 0 < N i := by linarith
    rw [Function.comp_apply,Function.comp_apply,
      show -(((E i:ℝ)/N i^3-log (N i)/N i)*N i) =
        log (N i) + -((E i:ℝ)/N i^2) by field_simp; ring,exp_add,exp_log t]
    exact mul_le_mul_of_nonneg_left (step_power_compare n e).2.1 t.le
  obtain ⟨_,a,q,_⟩ := sweep_late l g u
  have z : Tendsto (fun i => tailLoad (N i) (E i)) atTop (𝓝 0) := by
    have m := j.sub q
    rw [sub_zero] at m
    exact m.congr (fun i => by rw [tailLoad,sub_mul,one_mul])
  refine ⟨z,?_⟩
  filter_upwards [a,sweep_room l g u 1,z.eventually_lt_const one_pos] with i t y h
  exact ⟨t,y h.le⟩

theorem sweep_cubic (l : Tendsto (fun i => (Fintype.card (V i):ℝ)) atTop atTop)
    (t : ∀ᶠ i in atTop, 2 ≤ D i ∧ D i < K i ∧ sliceGrid (D i) (K i) (E i) ∧ 0 < E i)
    (p : 0 < x) (w : Tendsto (fun i => (E i:ℝ)/(Fintype.card (V i):ℝ)^3) atTop (𝓝 x)) :
    Tendsto (fun i => (conePeak (V i) (D i) (K i) - 1) /
      (exp (-((E i:ℝ)/(Fintype.card (V i):ℝ)^2))/Fintype.card (V i)))
        atTop (𝓝 (exp (-x))) := by
  obtain ⟨a,b⟩ := sweep_cubic_load l (t.mono (fun _ v => v.2.2.2)) p w
  have f := (tendsto_const_nhds (x:=(1:ℝ))).add (a.mul (rung_unit l).2)
  rw [zero_mul,add_zero] at f
  have h := (((rung_fraction l).mul (rung_unit l).1).mul (sweep_power_drift l w)).div f one_ne_zero
  rw [one_mul,one_mul,div_one] at h
  apply h.congr'
  filter_upwards [t,b,l.eventually_ge_atTop 2] with i y u n
  have r := (width_log n).1
  have m : 0 < (Fintype.card (V i):ℝ)-1 := by linarith
  rw [Pi.div_apply,(slice_peak (V i) y.1 y.2.1 y.2.2.1 u.1 u.2).1,
    add_sub_cancel_left,stepGain,tailLoad,pow_succ]
  field_simp
  ring

end FormalResearch.Discrete.Paths.Fan
