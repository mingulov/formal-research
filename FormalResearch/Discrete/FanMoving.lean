import FormalResearch.Discrete.FanSpikeFloor

/-!
# A moving-width criterion for relative tails

Use a dimension condition only on the missing-degree scale X.
The alphabet size never enters the logarithmic estimates.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


theorem width_small (s : ℕ → ℕ) (X : ℕ → ℝ)
    (hs : ∀ᶠ n in atTop, 1 ≤ s n) (large : Tendsto X atTop atTop)
    (thin : Tendsto (fun n => (s n:ℝ) * log (2*s n:ℝ) / log (X n)) atTop (𝓝 0)) :
    Tendsto (fun n => (s n:ℝ) / log (X n)) atTop (𝓝 0) := by
  have two := log_pos (by norm_num : (1:ℝ)<2)
  have f := thin.div_const (log 2)
  rw [zero_div] at f
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds f ?_ ?_
  · filter_upwards [large.eventually (eventually_gt_atTop 1)] with n h
    exact div_nonneg (Nat.cast_nonneg _) (log_pos h).le
  filter_upwards [hs,large.eventually (eventually_gt_atTop 1)] with n b h
  have g : (1:ℝ) ≤ s n := by exact_mod_cast b
  have z := Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith : 2 ≤ 2*(s n:ℝ))
  rw [le_div_iff₀ two,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left z (Nat.cast_nonneg _)) (log_pos h).le

theorem tol_window (s : ℕ → ℕ) (X : ℕ → ℝ)
    (hs : ∀ᶠ n in atTop, 1 ≤ s n) (large : Tendsto X atTop atTop)
    (thin : Tendsto (fun n => (s n:ℝ) * log (2*s n:ℝ) / log (X n)) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, 4*log (X n) ≤ X n * (edgeTol (s n) η ^ 2)^s n := by
  have u := width_small s X hs large thin
  have a := tendsto_log_atTop.comp large
  have b : Tendsto (fun n => log (log (X n))/log (X n)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp a
  have g := (a.const_div_atTop (log 4)).add b
  have z := (((u.mul_const (log η + log 2)).sub thin).const_mul 2).const_add 1
  norm_num only [zero_add,zero_mul,sub_zero,mul_zero,add_zero] at g z
  filter_upwards [hs,large.eventually (eventually_gt_atTop 1),
    g.eventually_lt z zero_lt_one] with n i h t
  have xp := zero_lt_one.trans h
  have v := log_pos h
  have p := tol_pos i hη
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by positivity) v.ne',
    Real.log_mul xp.ne' (by positivity),log_pow,log_pow,edgeTol,log_div hη.ne' (by positivity)]
  have l : log 4 / log (X n) + log (log (X n))/log (X n) <
       1+2*((s n:ℝ)/log (X n)*(log η + log 2) - (s n:ℝ)*log (2*s n:ℝ)/log (X n)) := t
  rw [log_mul (by positivity) (by positivity)] at l
  field_simp at l
  push_cast
  linarith only [l]

theorem portion_small (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    {η : ℝ} (h : η ≤ 1) (g : 1 < η * scaleLoss d P)
    (thin : 4*log (scaleLoss d P) ≤ scaleLoss d P * (edgeTol s η ^ 2)^s) :
    2 * portion d P η ≤ stepAt s P * (edgeTol s η ^ 2)^s := by
  have l := log_pos g
  have t : (2:ℝ) ≤ d := by exact_mod_cast hd
  have dp : 0 < (d:ℝ) := by positivity
  have x : 0 < scaleLoss d P := mul_pos dp (sub_pos.mpr pl)
  have v := Real.log_le_log (zero_lt_one.trans g) (mul_le_of_le_one_left x.le h)
  have m : 2*portion d P η ≤ 4 * log (scaleLoss d P) / d := by
    rw [portion,← mul_div_assoc,div_le_div_iff₀ (by linarith) dp]
    linarith only [mul_le_mul_of_nonneg_right v dp.le,
      mul_nonneg (by linarith : 0 ≤ log (scaleLoss d P)) (by linarith :
        0 ≤ (d:ℝ)-2+2*log (η*scaleLoss d P))]
  refine m.trans ((div_le_iff₀ dp).mpr (thin.trans ?_))
  unfold scaleLoss
  rw [mul_comm (d:ℝ),mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (step_ge s hp pl) (by positivity)) dp.le

end FormalResearch.Discrete.Paths.Fan
