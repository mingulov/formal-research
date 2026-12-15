import FormalResearch.Discrete.FanSliceCritical

/-!
# Scaling a rectangular support by its fraction of columns

All fractions strictly between zero and one are available at
every sufficiently large width, up to the rounding of one column.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {N B Q : ℕ → ℝ} {D K E : ℕ → ℕ} {x y a b n : ℝ}

theorem slice_floor_scale (l : Tendsto N atTop atTop) (p : 0 < b) :
    Tendsto (fun i => (⌊b*N i⌋₊:ℝ)/N i) atTop (𝓝 b) := by
  have a := (tendsto_const_nhds (x:=b)).sub ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop l)
  rw [sub_zero] at a
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' a tendsto_const_nhds
  · filter_upwards [l.eventually_gt_atTop 0] with i g
    rw [le_div_iff₀ g,sub_mul,div_mul_cancel₀ _ g.ne']
    linarith only [Nat.lt_floor_add_one (b*N i)]
  filter_upwards [l.eventually_gt_atTop 0] with i g
  exact (div_le_iff₀ g).mpr (Nat.floor_le (mul_nonneg p.le g.le))

theorem slice_decay_scale (l : Tendsto N atTop atTop) (p : 0 < b)
    (w : Tendsto (fun i => B i/N i) atTop (𝓝 b)) :
    Tendsto (fun i => N i^2*(1-sliceQ (N i) (B i))) atTop (𝓝 (1/b)) ∧
    Tendsto (fun i => N i^2*(-log (sliceQ (N i) (B i)))) atTop (𝓝 (1/b)) := by
  have a := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp l)
  have h : ∀ᶠ i in atTop, 0 < N i ∧ 0 < B i := by
    filter_upwards [l.eventually_gt_atTop 0,(tendsto_order.mp w).1 _ p] with i n z
    exact ⟨n,(div_pos_iff_of_pos_right n).mp z⟩
  have c : Tendsto (fun i => N i^2*(1-sliceQ (N i) (B i))) atTop (𝓝 (1/b)) := by
    have f := w.add a
    rw [add_zero] at f
    apply ((tendsto_const_nhds (x:=(1:ℝ))).div f p.ne').congr'
    filter_upwards [h] with i t
    obtain ⟨n,z⟩ := t
    rw [Pi.div_apply,Function.comp_apply,sliceQ]
    field_simp
    ring
  have u := (tendsto_const_nhds (x:=(1:ℝ))).div w p.ne'
  refine ⟨c,tendsto_of_tendsto_of_tendsto_of_le_of_le' c u ?_ ?_⟩
  · filter_upwards [h] with i t
    obtain ⟨n,z⟩ := t
    have j := log_le_sub_one_of_pos (show 0 < sliceQ (N i) (B i) by unfold sliceQ; positivity)
    exact mul_le_mul_of_nonneg_left (by linarith only [j]) (sq_nonneg _)
  filter_upwards [h] with i t
  obtain ⟨n,z⟩ := t
  have j := one_sub_inv_le_log_of_pos
    (show 0 < sliceQ (N i) (B i) by unfold sliceQ; positivity)
  refine (mul_le_mul_of_nonneg_left (neg_le_neg j) (sq_nonneg _)).trans ?_
  rw [Pi.div_apply,sliceQ,inv_div]
  field_simp
  linarith

theorem slice_log_load (l : Tendsto N atTop atTop) (p : 0 < b)
    (w : Tendsto (fun i => B i/N i) atTop (𝓝 b))
    (u : Tendsto (fun i => (E i:ℝ)/(N i^2*log (N i))) atTop (𝓝 x)) :
    Tendsto (fun i => E i * (-log (sliceQ (N i) (B i)))/log (N i)) atTop (𝓝 (x/b)) := by
  have c := u.mul (slice_decay_scale l p w).2
  rw [← mul_div_assoc,mul_one] at c
  apply c.congr'
  filter_upwards [l.eventually_gt_atTop 1] with i z
  have n := zero_lt_one.trans z
  have j := log_pos z
  field_simp

end FormalResearch.Discrete.Paths.Fan
