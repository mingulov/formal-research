import FormalResearch.Discrete.FanRungPeak

/-!
# A staircase for the one-hole family, but not for the global optimum

At nonintegral reciprocal scale the fixed row profile loses a
strictly positive fraction of the already small optimal excess.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {N : ℕ → ℝ} {D K E : ℕ → ℕ} {x y : ℝ} {j : ℕ}

theorem rung_law (l : Tendsto N atTop atTop)
    (t : ∀ᶠ i in atTop, 2 ≤ D i ∧ D i < K i ∧ sliceGrid (D i) (K i) (E i) ∧ 2 ≤ E i)
    (u : Tendsto (fun i => (E i:ℝ)/(N i^2*log (N i))) atTop (𝓝 x))
    (p : 0 < x) (q : x < 1) (g : 1 ≤ j) (a : x*j < 1) (b : 1 < x*((j+1:ℕ):ℝ)) :
    Tendsto (fun i => N i^2 * (rungPeak (N i) (D i) (K i) - 1)) atTop (𝓝 (j:ℝ)) := by
  have h := t.mono (fun _ v => v.2.2.2)
  have v := rung_light l (mul_pos p (by positivity)) a (rung_scale_mul j u) j
  have s := (rung_units l j).div ((rung_unit l).2.pow j) (by simp)
  rw [one_pow,div_one] at s
  have f := s.max (rung_heavy l h u b)
  rw [max_eq_left (Nat.cast_nonneg j)] at f
  have c := ((rung_below l p q (rung_pred l h u)).1.const_mul 2)
  rw [mul_zero] at c
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' v f
  · filter_upwards [l.eventually_ge_atTop 2,t] with i n w
    exact mul_le_mul_of_nonneg_left (sub_le_sub
      (rung_choice n w.2.1 w.2.2.1 w.2.2.2 g) le_rfl) (sq_nonneg _)
  filter_upwards [l.eventually_ge_atTop 2,t,c.eventually_lt_const one_pos] with i n w y
  exact rung_upper n w.1 w.2.1 w.2.2.1 w.2.2.2 y.le j

theorem rung_loss {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, Nontrivial (V i)]
    (l : Tendsto (fun i => (Fintype.card (V i):ℝ)) atTop atTop)
    (t : ∀ᶠ i in atTop, 2 ≤ D i ∧ D i < K i ∧ sliceGrid (D i) (K i) (E i) ∧ 2 ≤ E i)
    (u : Tendsto (fun i => (E i:ℝ)/((Fintype.card (V i):ℝ)^2*log (Fintype.card (V i))))
      atTop (𝓝 x)) (p : 0 < x) (q : x < 1) (g : 1 ≤ j)
    (a : x*j < 1) (b : 1 < x*((j+1:ℕ):ℝ)) :
    Tendsto (fun i => (Fintype.card (V i):ℝ)^2 *
      (conePeak (V i) (D i) (K i) - rungPeak (Fintype.card (V i)) (D i) (K i)))
      atTop (𝓝 (1/x-j)) ∧
    (∀ᶠ i in atTop, ∀ (R : (Fin 2 → V i) → Prop) (s k : ℕ), 2 ≤ s → s < k →
      D i*k ≤ K i*s → widthRows R →
      starContrast (uniformPair (V i)) R s k < conePeak (V i) (D i) (K i)) := by
  have v := ((slice_wide l t u p q).sub (rung_law l t u p q g a b)).congr
    (f₂:=fun i => (Fintype.card (V i):ℝ)^2 *
      (conePeak (V i) (D i) (K i) - rungPeak (Fintype.card (V i)) (D i) (K i)))
    (fun _ => by ring)
  have y : 0 < 1/x-j := by
    rw [sub_pos,lt_div_iff₀ p,mul_comm]
    exact a
  refine ⟨v,?_⟩
  filter_upwards [(tendsto_order.mp v).1 _ y] with i z
  intro R s k h r m w
  have f := sub_pos.mp (pos_of_mul_pos_right z (sq_nonneg _))
  refine lt_of_le_of_lt (le_csSup ?_ ?_) f
  · have n : 1 ≤ (Fintype.card (V i):ℝ) := by exact_mod_cast (Fintype.card_pos (α:=V i))
    refine ⟨widthTop (Fintype.card (V i)),?_⟩
    rintro _ ⟨d,k,_,_,_,rfl⟩
    exact (div_le_self (zero_le_one.trans (widthBound_one n d))
      (widthBound_one n k)).trans (min_le_left _ _)
  rw [rung_realize w]
  exact ⟨s,k,h,r,m,rfl⟩

end FormalResearch.Discrete.Paths.Fan
