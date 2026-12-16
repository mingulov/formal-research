import FormalResearch.Discrete.FanRungLaw

/-!
# The boundary between adjacent staircase levels

A bounded rounding shift of the starting degree does not affect
the logistic term.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {N : ℕ → ℝ} {D K E : ℕ → ℕ} {x y : ℝ} {j : ℕ}

theorem rung_window_fraction (l : Tendsto N atTop atTop) (g : 1 ≤ j)
    (u : Tendsto (fun i => ((E i*j:ℕ):ℝ)/N i^2 - log (N i)) atTop (𝓝 y)) :
    Tendsto (fun i => (E i:ℝ)/(N i^2 * log (N i))) atTop (𝓝 (1/j)) := by
  have f := ((u.div_atTop (tendsto_log_atTop.comp l)).add_const 1).div_const (j:ℝ)
  rw [zero_add] at f
  apply f.congr'
  filter_upwards [l.eventually_gt_atTop 1] with i n
  have p := zero_lt_one.trans n
  have h := log_pos n
  rw [Nat.cast_mul,Function.comp_apply]
  field_simp
  ring

theorem rung_window_pred (l : Tendsto N atTop atTop) (h : ∀ᶠ i in atTop, 2 ≤ E i)
    (u : Tendsto (fun i => ((E i*j:ℕ):ℝ)/N i^2 - log (N i)) atTop (𝓝 y)) :
    Tendsto (fun i => (((E i-1)*j:ℕ):ℝ)/N i^2 - log (N i)) atTop (𝓝 y) := by
  have f := u.sub ((tendsto_const_nhds (x:=(j:ℝ))).div_atTop
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp l))
  rw [sub_zero] at f
  apply f.congr'
  filter_upwards [h] with i p
  rw [Function.comp_apply,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ E i),
    Nat.cast_one]
  ring

theorem rung_window_limit (l : Tendsto N atTop atTop)
    (u : Tendsto (fun i => (D i:ℝ)/N i^2 - log (N i)) atTop (𝓝 y)) (j : ℕ) :
    Tendsto (fun i => N i^2 * (rungRatio (N i) (D i) j - 1)) atTop
      (𝓝 (j/(exp y+1))) ∧
    Tendsto (fun i => N i^2 * (widthBound (N i) (D i) /
      widthBound (N i) (D i+j) - 1)) atTop (𝓝 (j/(exp y+1))) := by
  have a := tail_load_limit l u
  have t := (rung_units l j).div
    ((a.inv₀ (exp_pos _).ne').add ((rung_unit l).2.pow j)) (by positivity)
  rw [exp_neg,inv_inv,one_pow] at t
  have f : Tendsto (fun i => N i^2 * (rungRatio (N i) (D i) j - 1)) atTop
      (𝓝 (j/(exp y+1))) := by
    apply t.congr'
    filter_upwards [l.eventually_ge_atTop 2] with i v
    have q := (width_log v).1
    have n : 0 < N i-1 := by linarith
    rw [Pi.div_apply,tailLoad,rungRatio,pow_add]
    field_simp
    ring
  refine ⟨f,f.congr' ?_⟩
  filter_upwards [l.eventually_ge_atTop 2,step_room_eventually l u] with i v h
  rw [step_unclipped v h,step_unclipped v (step_room_mono v h (Nat.le_add_right _ _)),rungRatio]

end FormalResearch.Discrete.Paths.Fan
