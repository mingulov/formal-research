import FormalResearch.Discrete.FanLogLoss

/-!
# A uniform absolute-error window

These inequalities hold eventually for all densities at once.
The upper and lower normalizations differ at very small densities.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


theorem flank (hs : 1 ≤ s) (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (hη : 0 < η) (h : η ≤ 1/8) (hr : 2 * retained d ≤ η * (η^3)^s)
    (h₁ : loss d * log d / d ≤ 1+η) (h₂ : loss d * shift η d ≤ η)
    (h₃ : loss d/d ≤ η) :
    1-P-η ≤ priceAt s d P * chargeAt s d P/d ∧
    priceAt s d P * log d/d ≤ 1-P+8*η := by
  obtain ⟨one,u,b⟩ := generic_price hs hd hp pl
  have t := (retained_spec hd).1
  have dp : 0 < (d:ℝ) := by positivity
  have n := zero_le_one.trans one
  constructor
  · rw [div_le_iff₀ dp] at h₃
    rw [le_div_iff₀ dp]
    linarith only [h₃,b,u,mul_nonneg hp.le n]
  have z := uniform_rent hs hd hp pl hη h hr
  have a : priceAt s d P * retained d ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right u t.le) ?_
    rw [loss,inv_mul_cancel₀ t.ne']
  have f : priceAt s d P * log d / d ≤ priceAt s d P * retained d * (1+η) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₁ (mul_nonneg n t.le))
    rw [loss]
    field_simp
  linarith only [f,z,h₂,mul_le_mul_of_nonneg_right a hη.le]

theorem uniform_flanks (s : ℕ → ℕ) (hs : ∀ᶠ d in atTop, 1 ≤ s d)
    (thin : Tendsto (fun d => (s d:ℝ)/log d) atTop (𝓝 0)) (hη : 0 < η) (h : η ≤ 1/8) :
    ∀ᶠ d in atTop, ∀ P : ℝ, 0 < P → P < 1 →
      1-P-η ≤ priceAt (s d) d P * chargeAt (s d) d P/d ∧
      priceAt (s d) d P * log d/d ≤ 1-P+8*η := by
  filter_upwards [hs,eventually_ge_atTop 2,loss_window s hη thin,
      growth.eventually_lt_const (show (1:ℝ) < 1+η by linarith),
      (loss_shift hη).eventually_lt_const hη,loss_tiny.eventually_lt_const hη]
    with d a b g t v z P hp pl
  exact flank a b hp pl hη h g t.le v.le z.le

theorem uniform_change (s : ℕ → ℕ) (hs : ∀ᶠ d in atTop, 1 ≤ s d)
    (thin : Tendsto (fun d => (s d:ℝ)/log d) atTop (𝓝 0))
    {ρ : ℝ} (low : 0 < ρ) (hη : 0 < η) :
    ∀ᶠ d in atTop, ∀ P : ℝ, ρ ≤ P → P < 1 →
      priceAt (s d) d P * chargeAt (s d) d P/d ≤
        priceAt (s d) d P * log d/d + η := by
  have k := (loss_width s thin).mul_const (-log ρ)
  rw [zero_mul] at k
  filter_upwards [hs,eventually_ge_atTop 2,k.eventually_lt_const hη] with d a b g P hp pl
  have dp : 0 < (d:ℝ) := by positivity
  obtain ⟨one,u,_⟩ := generic_price a b (low.trans_le hp) pl
  have n := zero_le_one.trans one
  have q := mul_le_mul u (neg_le_neg (Real.log_le_log low hp))
    (neg_nonneg.mpr (Real.log_neg (low.trans_le hp) pl).le) (n.trans u)
  rw [div_mul_eq_mul_div,div_lt_iff₀ dp] at g
  rw [chargeAt,div_le_iff₀ dp,add_mul,div_mul_cancel₀ _ dp.ne']
  linarith only [g,mul_le_mul_of_nonneg_right q (Nat.cast_nonneg (s d))]

end FormalResearch.Discrete.Paths.Fan
