import FormalResearch.Discrete.FanSweepMiddle

/-!
# An excess estimate at and beyond the last step

With bounded scale, every bounded load eventually forces exact
one-step rigidity. Above the load cutoff the relative correction
is already small.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {N : ℕ → ℝ} {E : ℕ → ℕ} {x a b : ℝ}
variable {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, Nontrivial (V i)] {D K : ℕ → ℕ}

theorem sweep_room (l : Tendsto N atTop atTop) (g : ∀ᶠ i in atTop, 0 < E i)
    (w : Tendsto (fun i => sweepScale (N i) (E i)) atTop (𝓝 x)) (a : ℝ) :
    ∀ᶠ i in atTop, tailLoad (N i) (E i) ≤ a → sliceRoom (N i) (E i) := by
  obtain ⟨t,_,r,u⟩ := sweep_late l g w
  have v := (u.const_mul 2).mul_const (1+a)
  rw [mul_zero,zero_mul] at v
  filter_upwards [t.eventually_gt_atTop (1+3*(a+1)),v.eventually_lt_const one_pos,
    l.eventually_ge_atTop 2,r.eventually_lt_const (show (0:ℝ)<1/2 by norm_num)] with i y p n q
  intro h
  refine ⟨⟨q,lt_trans ?_ y⟩,lt_of_le_of_lt ?_ p⟩
  · rw [tailLoad] at h
    linarith only [h,q]
  have f := (width_log n).1
  exact mul_le_mul_of_nonneg_left (add_le_add_right h _) (by positivity)

theorem sweep_pin (l : Tendsto (fun i => (Fintype.card (V i):ℝ)) atTop atTop)
    (t : ∀ᶠ i in atTop, 2 ≤ D i ∧ D i < K i ∧ sliceGrid (D i) (K i) (E i) ∧ 0 < E i)
    (w : Tendsto (fun i => sweepScale (Fintype.card (V i)) (E i)) atTop (𝓝 x))
    (p : 0 < a) :
    ∀ᶠ i in atTop, let n := (Fintype.card (V i):ℝ)
      let r := sweepPrice (V i) (D i) (K i) * sweepCost n (E i)
      1-widthQ n ≤ r ∧ r ≤ max (1-widthQ n) (sweepCap n (E i)*(1+a)) := by
  have g := t.mono (fun _ v => v.2.2.2)
  obtain ⟨_,e,u,_⟩ := sweep_late l g w
  filter_upwards [t,e,l.eventually_ge_atTop 2,sweep_room l g w (1/a),
    u.eventually_lt_const (show (0:ℝ)<1/2 by norm_num)] with i v b n f j
  refine ⟨sweep_first (V i) v.1 v.2.1 v.2.2.1 b j,?_⟩
  rcases le_total (tailLoad (Fintype.card (V i)) (E i)) (1/a) with h|h
  · exact (sweep_exact (V i) v.1 v.2.1 v.2.2.1 b (f h)).le.trans (le_max_left _ _)
  have y := (sweep_pos n v.2.2.2).2
  refine le_trans ?_ (le_max_right _ _)
  refine mul_le_mul (sweep_upper (V i) v.1 v.2.1 v.2.2.1)
    (add_le_add_right ?_ _) y.2.2.le y.1.le
  have r := inv_anti₀ (one_div_pos.mpr p) h
  rwa [one_div,inv_inv] at r

end FormalResearch.Discrete.Paths.Fan
