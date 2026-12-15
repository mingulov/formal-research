import FormalResearch.Discrete.FanSweepPlace

/-!
# The large-scale branch with no restriction on the budget

The same construction handles power-size prices, order-one
amplification, and arbitrarily small excess above the grid scale.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {N : ℕ → ℝ} {E : ℕ → ℕ} {x a b : ℝ}
variable {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, Nontrivial (V i)] {D K : ℕ → ℕ}

theorem sweep_large
    (l : Tendsto (fun i => (Fintype.card (V i):ℝ)) atTop atTop)
    (t : ∀ᶠ i in atTop, 2 ≤ D i ∧ D i < K i ∧ sliceGrid (D i) (K i) (E i) ∧ 0 < E i)
    (w : Tendsto (fun i => sweepScale (Fintype.card (V i)) (E i)) atTop atTop) :
    Tendsto (fun i => sweepRatio (V i) (D i) (K i) (E i)) atTop (𝓝 1) := by
  let n (i) := (Fintype.card (V i):ℝ)
  have g := t.mono (fun _ v => v.2.2.2)
  have b := sweep_cap_large l g w
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro y r
    obtain ⟨a,ya,fa⟩ := exists_between (max_lt r zero_lt_one)
    have p := (max_lt_iff.mp ya).2
    obtain ⟨z,az,q⟩ := exists_between fa
    obtain ⟨j,s,f,c,m⟩ := sweep_place l g w (p.trans az) q
    have u := (tendsto_const_nhds (x:=a)).div c one_ne_zero
    rw [div_one] at u
    have d := u.mul m
    rw [mul_one] at d
    filter_upwards [t,b,s,l.eventually_ge_atTop 2,(tendsto_order.mp j).1 _ az,
      f.eventually_lt_const (show (0:ℝ)<1/2 by norm_num),
      (tendsto_order.mp d).1 _ (max_lt_iff.mp ya).1] with i v e h o x k a₀
    let H := sweepGap (n i) (E i) z
    have he := v.2.2.2
    have hp : 0 < H := by change 2 ≤ H at h; omega
    have wj : 2 ≤ E i * H := h.trans (Nat.le_mul_of_pos_left _ he)
    have r := sweep_witness (V i) v.1 v.2.1 v.2.2.1 hp wj k
    have a₁ := sweep_discount o he hp p fa.le x.le
    have g₁ := (sweep_pos o he).2
    have g₂ := (sweep_pos o (show 0 < E i * H by omega)).2.2.2
    have d₁ := mul_le_mul_of_nonneg_right
      ((div_le_div_of_nonneg_right a₁ g₂.le).trans r) g₁.2.2.le
    refine a₀.trans_le ?_
    rw [sweepRatio,e,le_div_iff₀ g₁.1]
    exact le_trans (le_of_eq (by rw [Pi.div_apply]; unfold H n; ring)) d₁
  intro y r
  have f := (sweep_place l g w (by norm_num : (0:ℝ) < 1/2) (by norm_num)).2.2.2.2
  filter_upwards [t,b,l.eventually_ge_atTop 2,f.eventually_lt_const r] with i v e o j
  have g₁ := (sweep_pos o v.2.2.2).2
  rw [sweepRatio,e]
  refine lt_of_le_of_lt ((div_le_iff₀ g₁.1).mpr ?_) j
  rw [mul_comm (sweepCost _ _)]
  exact mul_le_mul_of_nonneg_right (sweep_upper (V i) v.1 v.2.1 v.2.2.1) g₁.2.2.le

end FormalResearch.Discrete.Paths.Fan
