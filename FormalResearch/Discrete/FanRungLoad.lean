import FormalResearch.Discrete.FanRungScale

/-!
# Controlling fixed and moving gap sizes

The large-gap bound is simultaneous for every gap beyond
the first integer larger than the reciprocal threshold.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {N : ℕ → ℝ} {D K E : ℕ → ℕ} {x y : ℝ} {j : ℕ}

theorem rung_pred (l : Tendsto N atTop atTop) (h : ∀ᶠ i in atTop, 2 ≤ E i)
    (u : Tendsto (fun i => (E i:ℝ)/(N i^2*log (N i))) atTop (𝓝 x)) :
    Tendsto (fun i => ((E i-1:ℕ):ℝ)/(N i^2*log (N i))) atTop (𝓝 x) := by
  have v := ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp l)).div_atTop (tendsto_log_atTop.comp l)
  have g := u.sub v
  rw [sub_zero] at g
  apply g.congr'
  filter_upwards [h] with i p
  rw [Nat.cast_sub (by omega : 1 ≤ E i),Nat.cast_one,sub_div,
    Function.comp_apply,Function.comp_apply,div_div]

theorem rung_scale_mul (j : ℕ)
    (u : Tendsto (fun i => (E i:ℝ)/(N i^2*log (N i))) atTop (𝓝 x)) :
    Tendsto (fun i => ((E i*j:ℕ):ℝ)/(N i^2*log (N i))) atTop (𝓝 (x*j)) := by
  exact (u.mul_const (j:ℝ)).congr (fun i => by rw [Nat.cast_mul,div_mul_eq_mul_div])

theorem rung_clip {n : ℝ} {d : ℕ} (v : 2 ≤ n) (a : widthQ n^d < 1/2) :
    widthBound n d = 1+tailLoad n d := by
  have p : 0 < n := by linarith
  have m := mul_pos p (show 0 < n-1 by linarith)
  apply min_eq_right
  unfold widthTop
  field_simp
  linarith only [mul_lt_mul_of_pos_left a m,
    mul_le_mul_of_nonneg_left v (show 0 ≤ n-1 by linarith)]

theorem rung_light (l : Tendsto N atTop atTop) (p : 0 < x) (r : x < 1)
    (u : Tendsto (fun i => (E i:ℝ)/(N i^2*log (N i))) atTop (𝓝 x)) (j : ℕ) :
    Tendsto (fun i => N i^2 * (widthBound (N i) (E i) /
      widthBound (N i) (E i+j) - 1)) atTop (𝓝 (j:ℝ)) := by
  obtain ⟨a,b⟩ := rung_below l p r u
  have f := (rung_units l j).div (b.inv_tendsto_atTop.add ((rung_unit l).2.pow j))
    (by simp)
  rw [one_pow,zero_add,div_one] at f
  apply f.congr'
  filter_upwards [l.eventually_ge_atTop 2,
    a.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)] with i v g
  have t := (width_log v).1
  have z := (width_range (by linarith : 1 ≤ N i)).2.1
  have y := (pow_le_pow_of_le_one t.le z.le (Nat.le_add_right (E i) j)).trans_lt g
  have m : 0 < tailLoad (N i) (E i) :=
    mul_pos (by linarith : 0 < N i-1) (pow_pos t _)
  rw [Pi.div_apply,Pi.inv_apply,rung_clip v g,rung_clip v y,show tailLoad (N i) (E i+j) =
    tailLoad (N i) (E i)*widthQ (N i)^j by rw [tailLoad,tailLoad,pow_add,mul_assoc]]
  field_simp
  ring

theorem rung_heavy (l : Tendsto N atTop atTop) (h : ∀ᶠ i in atTop, 2 ≤ E i)
    (u : Tendsto (fun i => (E i:ℝ)/(N i^2*log (N i))) atTop (𝓝 x))
    (r : 1 < x*j) :
    Tendsto (fun i => N i^2 * (j * ((N i-1)*widthQ (N i)^((E i-1)*j)) *
      (1-widthQ (N i)))) atTop (𝓝 0) := by
  have a := rung_above l r (rung_scale_mul j (rung_pred l h u))
  have f := ((rung_unit l).1.mul a).const_mul (j:ℝ)
  rw [mul_zero,mul_zero] at f
  exact f.congr fun i => by unfold tailLoad; ring

end FormalResearch.Discrete.Paths.Fan
