import FormalResearch.Discrete.FanRungEdge

/-!
# Logistic transitions clipped by the preceding rung

For j≥2 the global coefficient at this scale is j. On the
one-hole family the j-th increment is discounted by a logistic
factor, but the preceding increment remains available in full.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {N : ℕ → ℝ} {D K E : ℕ → ℕ} {x y : ℝ} {j : ℕ}

theorem rung_transition (l : Tendsto N atTop atTop)
    (t : ∀ᶠ i in atTop, 2 ≤ D i ∧ D i < K i ∧ sliceGrid (D i) (K i) (E i) ∧ 2 ≤ E i)
    (g : 2 ≤ j)
    (u : Tendsto (fun i => ((E i*j:ℕ):ℝ)/N i^2 - log (N i)) atTop (𝓝 y)) :
    Tendsto (fun i => N i^2 * (rungPeak (N i) (D i) (K i) - 1)) atTop
      (𝓝 (max ((j:ℝ)-1) (j/(exp y+1)))) := by
  have h := t.mono (fun _ v => v.2.2.2)
  have f := rung_window_fraction l (by omega) u
  have a : (1:ℝ) < j := by exact_mod_cast (by omega : 1 < j)
  have p : 0 < (1:ℝ)/j := by positivity
  have q : (1:ℝ)/j < 1 := (div_lt_one (zero_lt_one.trans a)).mpr a
  have z : (1:ℝ)/j * ((j-1:ℕ):ℝ) < 1 := by
    rw [div_mul_eq_mul_div,one_mul,Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one]
    exact (div_lt_one (zero_lt_one.trans a)).mpr (by linarith)
  have b : 1 < (1:ℝ)/j * ((j+1:ℕ):ℝ) := by
    rw [div_mul_eq_mul_div,one_mul,Nat.cast_add,Nat.cast_one]
    exact (one_lt_div (zero_lt_one.trans a)).mpr (by linarith)
  have m : 0 < ((j-1:ℕ):ℝ) := by exact_mod_cast (show 0 < j-1 by omega)
  have s := (rung_units l (j-1)).div ((rung_unit l).2.pow (j-1)) (by simp)
  rw [one_pow,div_one] at s
  have e := (s.max (rung_window_limit l (rung_window_pred l h u) j).1).max
    (rung_heavy l h f b)
  rw [max_eq_left (m.le.trans (le_max_left _ _)),Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one] at e
  have c := ((rung_below l p q (rung_pred l h f)).1.const_mul 2)
  rw [mul_zero] at c
  have v := (rung_light l (mul_pos p m) z (rung_scale_mul (j-1) f) (j-1)).max
    (rung_window_limit l u j).2
  rw [Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one] at v
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' v e
  · filter_upwards [l.eventually_ge_atTop 2,t] with i n w
    exact rung_edge_lower n w.2.1 w.2.2.1 w.2.2.2 g
  filter_upwards [l.eventually_ge_atTop 2,t,c.eventually_lt_const one_pos] with i n w r
  exact rung_edge n w.1 w.2.1 w.2.2.1 w.2.2.2 r.le j

theorem rung_edge_loss {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, Nontrivial (V i)]
    (l : Tendsto (fun i => (Fintype.card (V i):ℝ)) atTop atTop)
    (t : ∀ᶠ i in atTop, 2 ≤ D i ∧ D i < K i ∧ sliceGrid (D i) (K i) (E i) ∧ 2 ≤ E i)
    (g : 2 ≤ j)
    (u : Tendsto (fun i => ((E i*j:ℕ):ℝ)/(Fintype.card (V i):ℝ)^2 -
      log (Fintype.card (V i))) atTop (𝓝 y)) :
    let gap := (j:ℝ) - max ((j:ℝ)-1) (j/(exp y+1))
    0 < gap ∧ Tendsto (fun i => (Fintype.card (V i):ℝ)^2 *
      (conePeak (V i) (D i) (K i) - rungPeak (Fintype.card (V i)) (D i) (K i)))
      atTop (𝓝 gap) := by
  intro gap
  have a : (1:ℝ) < j := by exact_mod_cast (by omega : 1 < j)
  have z := zero_lt_one.trans a
  have q : (1:ℝ)/j < 1 := (div_lt_one z).mpr a
  have w := slice_wide l t (rung_window_fraction l (by omega) u) (by positivity) q
  rw [one_div,one_div,inv_inv] at w
  refine ⟨sub_pos.mpr (max_lt (by linarith) ?_),?_⟩
  · rw [div_lt_iff₀ (by positivity)]
    linarith only [mul_pos z (exp_pos y)]
  exact (w.sub (rung_transition l t g u)).congr fun i => by ring

end FormalResearch.Discrete.Paths.Fan
