import FormalResearch.Discrete.FanSliceLoad

/-!
# The scaled gain of a rectangle plus one cell

The coefficient is the reciprocal column fraction. By adjusting
that fraction, the coefficient can vary continuously.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {N B Q : ℕ → ℝ} {D K E : ℕ → ℕ} {x y a b n : ℝ}

theorem slice_base_eq (p : 0 < n) (g : 0 < b) :
    sliceBase n b = n^2*(1-sliceQ n b)/n := by
  unfold sliceBase sliceQ
  field_simp
  ring

theorem slice_gain_eq {e : ℕ} (p : 0 < n) (g : 0 < b)
    (h : sliceBase n b + sliceQ n b^e < 1) :
    n^2 * (sliceValue n b e / sliceValue n b (e+1) - 1) =
      n^2*(1-sliceQ n b)/(sliceQ n b + n^2*(1-sliceQ n b)/(n*sliceQ n b^e)) := by
  have z : 0 < sliceQ n b := by unfold sliceQ; positivity
  have y : 0 < sliceBase n b := by unfold sliceBase; positivity
  have l : sliceQ n b < 1 := by unfold sliceQ; rw [div_lt_one (by positivity)]; linarith
  have f := (add_le_add_right (pow_le_pow_of_le_one z.le l.le (Nat.le_succ e))
    (sliceBase n b)).trans h.le
  rw [sliceValue,sliceValue,min_eq_right h.le,min_eq_right f,pow_succ (sliceQ n b) e,
    ← div_div,← slice_base_eq p g]
  field_simp
  ring

theorem slice_gain_limit (l : Tendsto N atTop atTop) (p : 0 < x) (r : x < b)
    (w : Tendsto (fun i => B i/N i) atTop (𝓝 b))
    (u : Tendsto (fun i => (E i:ℝ)/(N i^2*log (N i))) atTop (𝓝 x)) :
    Tendsto (fun i => N i^2 * (sliceValue (N i) (B i) (E i) /
      sliceValue (N i) (B i) (E i+1) - 1)) atTop (𝓝 (1/b)) := by
  have z := p.trans r
  have t := (slice_decay_scale l z w).1
  have h : ∀ᶠ i in atTop, 0 < N i ∧ 0 < B i := by
    filter_upwards [l.eventually_gt_atTop 0,(tendsto_order.mp w).1 _ z] with i n a
    exact ⟨n,(div_pos_iff_of_pos_right n).mp a⟩
  have a : Tendsto (fun i => sliceBase (N i) (B i)) atTop (𝓝 0) := by
    apply (t.div_atTop l).congr'
    filter_upwards [h] with i n
    exact (slice_base_eq n.1 n.2).symm
  have q : Tendsto (fun i => sliceQ (N i) (B i)) atTop (𝓝 1) := by
    have v := (tendsto_const_nhds (x:=(1:ℝ))).sub (a.div_atTop l)
    rw [sub_zero] at v
    apply v.congr'
    filter_upwards [h] with i n
    have y := n.1
    rw [slice_base_eq n.1 n.2]
    field_simp
    ring
  obtain ⟨b₀,b₁⟩ := slice_power_load l p r w u
  have f := t.div (q.add (t.div_atTop b₁)) (by norm_num)
  rw [add_zero,div_one] at f
  have k := a.add b₀
  rw [add_zero] at k
  apply f.congr'
  filter_upwards [h,k.eventually_lt_const one_pos] with i n s
  exact (slice_gain_eq n.1 n.2 s).symm

end FormalResearch.Discrete.Paths.Fan
