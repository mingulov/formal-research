import FormalResearch.Discrete.FanSweepLate

/-!
# The bounded scale above one

The continuous, not the rounded, law for adjustable rectangles
is the input here.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {N : ℕ → ℝ} {E : ℕ → ℕ} {x a b : ℝ}
variable {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, Nontrivial (V i)] {D K : ℕ → ℕ}

theorem sweep_middle
    (l : Tendsto (fun i => (Fintype.card (V i):ℝ)) atTop atTop)
    (t : ∀ᶠ i in atTop, 2 ≤ D i ∧ D i < K i ∧ sliceGrid (D i) (K i) (E i) ∧ 0 < E i)
    (p : 1 < x)
    (w : Tendsto (fun i => sweepScale (Fintype.card (V i)) (E i)) atTop (𝓝 x)) :
    Tendsto (fun i => sweepRatio (V i) (D i) (K i) (E i)) atTop (𝓝 1) := by
  have g := t.mono (fun _ v => v.2.2.2)
  have e := (sweep_late l g w).2.1
  have u := sweep_reciprocal (zero_lt_one.trans p) w
  have a := zero_lt_one.trans p
  have b := (div_lt_one a).mpr p
  have c := sweep_cost_limit (rung_below l (one_div_pos.mpr a) b u).2
  have f := (sweep_cap_limit l g w).2
  rw [max_eq_right p.le] at f
  have y := slice_wide (D:=D) (K:=K) l
    ((t.and e).mono (fun _ h => ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.2⟩)) u (one_div_pos.mpr a) b
  rw [one_div,one_div,inv_inv] at y
  have v : Tendsto (fun i => conePeak (V i) (D i) (K i)) atTop (𝓝 1) := by
    have j := (y.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp l)).add_const 1
    rw [zero_add] at j
    apply j.congr
    intro i
    rw [Function.comp_apply,mul_div_cancel_left₀ _ (by positivity),sub_add_cancel]
  have j := ((y.mul c).div v one_ne_zero).div f a.ne'
  rw [mul_one,div_one,div_self a.ne'] at j
  apply j.congr'
  filter_upwards [t,l.eventually_ge_atTop 2] with i h n
  have m := (sweep_pos n h.2.2.2).2.2.1
  have r : 0 < conePeak (V i) (D i) (K i) :=
    zero_lt_one.trans_le ((le_max_left _ _).trans (cone_finite (V i) h.1 h.2.1).1)
  simp only [Pi.div_apply,sweepRatio,sweepPrice]
  field_simp

end FormalResearch.Discrete.Paths.Fan
