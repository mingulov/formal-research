import FormalResearch.Discrete.FanSweepPin

/-!
# The final-step branch, including arbitrarily small loads

No absolute-error inference is used when the leading term
is exponentially small.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {N : ℕ → ℝ} {E : ℕ → ℕ} {x a b : ℝ}
variable {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, Nontrivial (V i)] {D K : ℕ → ℕ}

theorem sweep_small
    (l : Tendsto (fun i => (Fintype.card (V i):ℝ)) atTop atTop)
    (t : ∀ᶠ i in atTop, 2 ≤ D i ∧ D i < K i ∧ sliceGrid (D i) (K i) (E i) ∧ 0 < E i)
    (p : x ≤ 1)
    (w : Tendsto (fun i => sweepScale (Fintype.card (V i)) (E i)) atTop (𝓝 x)) :
    Tendsto (fun i => sweepRatio (V i) (D i) (K i) (E i)) atTop (𝓝 1) := by
  let n (i) := (Fintype.card (V i):ℝ)
  have g := t.mono (fun _ v => v.2.2.2)
  obtain ⟨c,b⟩ := sweep_cap_limit l g w
  rw [max_eq_left p] at b
  have f := (rung_unit l).1
  have h : Tendsto (fun i => n i^2 * (sweepPrice (V i) (D i) (K i) *
      sweepCost (n i) (E i))) atTop (𝓝 1) := by
    refine tendsto_order.mpr ⟨?_,?_⟩
    · intro y a
      filter_upwards [sweep_pin l t w one_pos,(tendsto_order.mp f).1 _ a] with i u v
      exact v.trans_le (mul_le_mul_of_nonneg_left u.1 (sq_nonneg _))
    intro y a
    obtain ⟨r,u,v⟩ := exists_between a
    have q := sub_pos.mpr u
    have m : max 1 (x*(1+(r-1))) < y := by
      rw [add_sub_cancel]
      exact max_lt a ((mul_le_of_le_one_left (zero_lt_one.trans u).le p).trans_lt v)
    have j := f.max (c.mul_const (1+(r-1)))
    filter_upwards [sweep_pin l t w q,j.eventually_lt_const m] with i t₁ t₂
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left t₁.2 (sq_nonneg _)) ?_
    rw [mul_max_of_nonneg _ _ (sq_nonneg _),← mul_assoc]
    exact t₂
  have j := h.div b one_ne_zero
  rw [div_one] at j
  refine j.congr fun i => ?_
  rw [Pi.div_apply,sweepRatio]
  exact mul_div_mul_left _ _ (show n i^2 ≠ 0 by unfold n; positivity)

end FormalResearch.Discrete.Paths.Fan
