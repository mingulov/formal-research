import FormalResearch.Discrete.FanFixedPrice

/-!
# Two limits with nonconstant density

No uniform comparison near P = 1 is assumed here. Large width
and vanishing density lead to different normalizations.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


theorem price_tends_one (s d : ℕ → ℕ) (P : ℕ → ℝ)
    (hs : ∀ᶠ n in atTop, 2 ≤ s n) (hd : ∀ᶠ n in atTop, 2 ≤ d n)
    (hp : ∀ᶠ n in atTop, 0 < P n ∧ P n < 1)
    (wide : Tendsto (fun n => (s n:ℝ)*(-log (P n))/d n) atTop atTop) :
    Tendsto (fun n => priceAt (s n) (d n) (P n)) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [hs,hd,hp,wide.eventually (eventually_gt_atTop (1/ε))] with n a b c e
  have t : (2:ℝ) ≤ d n := by exact_mod_cast b
  have p := mul_pos (by positivity : 0 < (s n:ℝ)) (neg_pos.mpr (Real.log_neg c.1 c.2))
  obtain ⟨one,cost⟩ := price_distance a b c.1 c.2
  have g := mul_nonneg (sub_nonneg.mpr one)
    (Real.log_nonneg (by linarith : 1 ≤ (d n:ℝ)-1))
  have z := (div_lt_div_iff₀ he (by positivity : 0 < (d n:ℝ))).mp e
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr one)]
  apply lt_of_mul_lt_mul_right _ p.le
  linarith only [cost,g,z]

theorem price_squeeze (hs : 2 ≤ s) (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1) :
    1-P-loss d/d ≤ priceAt s d P * chargeAt s d P/d ∧
    priceAt s d P * chargeAt s d P/d ≤ 1 + chargeAt s d P/d + loss d/d := by
  obtain ⟨one,cost⟩ := price_distance hs hd hp pl
  have t : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have dp : 0 < (d:ℝ) := by positivity
  have v := biclique_cost hs hd hp pl
  have a : priceAt s d P ≤ loss d := v.2.trans (min_le_left _ _)
  have w : (1-P)*d / (log d - s*log P + (1-P)) ≤ priceAt s d P :=
    (le_max_right _ _).trans v.1
  have q := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg s) (Real.log_neg hp pl).le
  have g := (div_le_iff₀ (by linarith [Real.log_pos t])).mp w
  unfold chargeAt
  constructor
  · rw [le_div_iff₀ dp,sub_mul,div_mul_cancel₀ _ dp.ne']
    linarith only [a,g,mul_nonneg (zero_le_one.trans one) hp.le]
  · rw [div_le_iff₀ dp,add_mul,add_mul,div_mul_cancel₀ _ dp.ne',div_mul_cancel₀ _ dp.ne']
    linarith only [a,cost,mul_le_mul_of_nonneg_left (log_cost hd) (sub_nonneg.mpr one)]

theorem price_asymptotic (s : ℕ → ℕ) (P : ℕ → ℝ)
    (hs : ∀ᶠ d in atTop, 2 ≤ s d)
    (hp : ∀ᶠ d in atTop, 0 < P d ∧ P d < 1)
    (rare : Tendsto P atTop (𝓝 0))
    (thin : Tendsto (fun d => chargeAt (s d) d (P d)/d) atTop (𝓝 0)) :
    Tendsto (fun d => priceAt (s d) d (P d) * chargeAt (s d) d (P d)/d) atTop (𝓝 1) := by
  have a : Tendsto (fun d : ℕ => log d) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have b : Tendsto (fun d : ℕ => loss d/d) atTop (𝓝 0) := by
    have u := growth.mul a.inv_tendsto_atTop
    rw [mul_zero] at u
    refine u.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with d hd
    have p : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
    have f := log_pos p
    dsimp only [Pi.inv_apply]
    field_simp
  have l := (rare.const_sub 1).sub b
  have h := (thin.const_add 1).add b
  simp only [sub_zero] at l
  simp only [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l h ?_ ?_
  · filter_upwards [hs,eventually_ge_atTop 2,hp] with d a b c
    exact (price_squeeze a b c.1 c.2).1
  · filter_upwards [hs,eventually_ge_atTop 2,hp] with d a b c
    exact (price_squeeze a b c.1 c.2).2

end FormalResearch.Discrete.Paths.Fan
