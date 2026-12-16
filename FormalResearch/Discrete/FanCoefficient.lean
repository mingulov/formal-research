import FormalResearch.Discrete.FanFlanks

/-!
# The sharp density coefficient for thin rectangles

The error is absolute. Densities may approach one; no relative
asymptotic is inferred there. The second version also handles
densities tending to zero, with the log(1/P) correction.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


theorem price_uniform_above (s : ℕ → ℕ) (hs : ∀ᶠ d in atTop, 1 ≤ s d)
    (thin : Tendsto (fun d => (s d:ℝ)/log d) atTop (𝓝 0))
    {ρ ε : ℝ} (low : 0 < ρ) (he : 0 < ε) :
    ∀ᶠ d in atTop, ∀ P : ℝ, ρ ≤ P → P < 1 →
      |priceAt (s d) d P * log d/d - (1-P)| < ε := by
  let a := min (ε/10) (1/8)
  have pa : 0 < a := by unfold a; positivity
  have b : a ≤ ε/10 := min_le_left _ _
  filter_upwards [uniform_flanks s hs thin pa (min_le_right _ _),
      uniform_change s hs thin low pa] with d u v P p q
  obtain ⟨l,h⟩ := u P (low.trans_le p) q
  have z := v P p q
  rw [abs_lt]
  constructor <;> linarith

theorem fixed_coefficient (s : ℕ → ℕ) (hs : ∀ᶠ d in atTop, 1 ≤ s d)
    (thin : Tendsto (fun d => (s d:ℝ)/log d) atTop (𝓝 0))
    (hp : 0 < P) (pl : P < 1) :
    Tendsto (fun d => priceAt (s d) d P * log d/d) atTop (𝓝 (1-P)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [price_uniform_above s hs thin hp he] with d g
  rw [Real.dist_eq]
  exact g P le_rfl pl

theorem price_uniform_all (s : ℕ → ℕ) (hs : ∀ᶠ d in atTop, 2 ≤ s d)
    (thin : Tendsto (fun d => (s d:ℝ)/log d) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d in atTop, ∀ P : ℝ, 0 < P → P < 1 →
      -ε < priceAt (s d) d P * chargeAt (s d) d P/d - (1-P) ∧
      priceAt (s d) d P * chargeAt (s d) d P/d - (1-P) < ε + chargeAt (s d) d P/d := by
  let a := min (ε/10) (1/8)
  have pa : 0 < a := by unfold a; positivity
  have b : a ≤ ε/10 := min_le_left _ _
  have ps : ∀ᶠ d in atTop, 1 ≤ s d := hs.mono (by intro d g; omega)
  filter_upwards [uniform_flanks s ps thin pa (min_le_right _ _),uniform_change s ps thin pa pa,
      hs,eventually_ge_atTop 2,loss_tiny.eventually_lt_const pa] with d u v t j m P p q
  obtain ⟨l,h⟩ := u P p q
  refine ⟨by linarith,?_⟩
  rcases le_total P a with w|w
  · have z := (price_squeeze t j p q).2
    linarith
  have z := v P w q
  have g : 0 ≤ chargeAt (s d) d P := sub_nonneg.mpr (le_trans
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (Real.log_neg p q).le)
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega))))
  linarith only [z,h,b,he,div_nonneg g (Nat.cast_nonneg d)]

theorem variable_coefficient (s : ℕ → ℕ) (P : ℕ → ℝ)
    (hs : ∀ᶠ d in atTop, 2 ≤ s d) (hp : ∀ᶠ d in atTop, 0 < P d ∧ P d < 1)
    (thin : Tendsto (fun d => (s d:ℝ)/log d) atTop (𝓝 0))
    (charge : Tendsto (fun d => chargeAt (s d) d (P d)/d) atTop (𝓝 0)) :
    Tendsto (fun d => priceAt (s d) d (P d) * chargeAt (s d) d (P d)/d - (1-P d))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have g : 0 < ε/2 := by positivity
  filter_upwards [price_uniform_all s hs thin g,hp,charge.eventually_lt_const g] with d f a z
  obtain ⟨l,h⟩ := f (P d) a.1 a.2
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor <;> linarith

end FormalResearch.Discrete.Paths.Fan
