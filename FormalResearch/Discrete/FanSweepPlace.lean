import FormalResearch.Discrete.FanSweepCap

/-!
# Placing the starting degree by rounding the gap

At diverging scale, h=floor(b n² log n/e) for fixed 0<b<1
makes D=eh asymptotic to b n² log n. No lower bound on e other
than positivity is required.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {N : ℕ → ℝ} {E : ℕ → ℕ} {x a b : ℝ}
variable {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, Nontrivial (V i)] {D K : ℕ → ℕ}

def sweepGap (n : ℝ) (e : ℕ) (b : ℝ) := ⌊b*sweepScale n e⌋₊

theorem sweep_cost_limit (w : Tendsto (fun i => tailLoad (N i) (E i)) atTop atTop) :
    Tendsto (fun i => sweepCost (N i) (E i)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x:=(1:ℝ))).add w.inv_tendsto_atTop
  rw [add_zero] at h
  exact h

theorem sweep_place (l : Tendsto N atTop atTop) (g : ∀ᶠ i in atTop, 0 < E i)
    (w : Tendsto (fun i => sweepScale (N i) (E i)) atTop atTop)
    (p : 0 < b) (q : b < 1) :
    let H := fun i => sweepGap (N i) (E i) b
    let J := fun i => E i * H i
    Tendsto (fun i => (H i:ℝ)/sweepScale (N i) (E i)) atTop (𝓝 b) ∧
    (∀ᶠ i in atTop, 2 ≤ H i) ∧
    Tendsto (fun i => widthQ (N i)^J i) atTop (𝓝 0) ∧
    Tendsto (fun i => sweepCost (N i) (J i)) atTop (𝓝 1) ∧
    Tendsto (fun i => sweepCost (N i) (E i)) atTop (𝓝 1) := by
  intro H J
  have r : Tendsto (fun i => (H i:ℝ)/sweepScale (N i) (E i)) atTop (𝓝 b) :=
    slice_floor_scale w p
  have m : ∀ᶠ i in atTop, 2 ≤ H i := by
    filter_upwards [(w.const_mul_atTop p).eventually_ge_atTop 2] with i u
    exact Nat.le_floor (by simpa using u)
  have f : Tendsto (fun i => (J i:ℝ)/(N i^2*log (N i))) atTop (𝓝 b) := by
    apply r.congr'
    filter_upwards [l.eventually_gt_atTop 1,g] with i n h
    have z := zero_lt_one.trans n
    have y := log_pos n
    rw [sweepScale,sweepRate,show J i = E i * H i from rfl,Nat.cast_mul]
    field_simp
  obtain ⟨u,v⟩ := rung_below l p q f
  refine ⟨r,m,u,sweep_cost_limit v,sweep_cost_limit (tendsto_atTop_mono' _ ?_ v)⟩
  filter_upwards [l.eventually_ge_atTop 1,m] with i n a
  obtain ⟨t,j,_⟩ := width_range n
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one t j.le (Nat.le_mul_of_pos_right _ (show 0 < H i by omega)))
    (sub_nonneg.mpr n)

theorem sweep_discount {n : ℝ} {e h : ℕ} (v : 2 ≤ n) (he : 0 < e)
    (u : 0 < h) (p : 0 < a) (g : a ≤ 1) (m : a ≤ (h:ℝ)/sweepScale n e) :
    a*sweepCap n e ≤ 1-widthQ n^h := by
  have f := (sweep_pos v he).1
  have z : 0 < n := by linarith
  have r : a*sweepRate n e ≤ (h:ℝ)/n^2 := by
    rw [sweepScale,le_div_iff₀ (by positivity)] at m
    rw [le_div_iff₀ (by positivity)]
    linarith only [m]
  refine (sweep_complement p g f).trans (sub_le_sub_left ?_ 1)
  exact (step_power_compare v u).2.1.trans (exp_le_exp.mpr (neg_le_neg r))

end FormalResearch.Discrete.Paths.Fan
