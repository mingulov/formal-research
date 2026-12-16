import FormalResearch.Discrete.FanDrop

/-!
# The near-complete regime at arbitrary width

Matching relative error on the correction itself, including when
the two dimensions stay fixed while the density tends to one.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


theorem price_near_one (hs : 1 ≤ s) (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (hη : 0 < η) (h : η ≤ 1/2) (small : missing s d P ≤ η^2) :
    1-6*η ≤ (priceAt s d P-1)/principal s d P ∧
    (priceAt s d P-1)/principal s d P ≤ 1+2*η := by
  obtain ⟨a,b⟩ := first_order hs hd hp pl hη h small
  obtain ⟨g,f,_⟩ := miss_bounds hs hd pl
  have one := (generic_price hs hd hp pl).1
  have pos := (inverse_bounds hs hd hp pl).1
  have e : inversePrice s d P * priceAt s d P = 1 :=
    inv_mul_cancel₀ (zero_lt_one.trans_le one).ne'
  rw [le_div_iff₀ g,div_le_iff₀ g]
  constructor
  · have t := mul_le_mul_of_nonneg_right one (sub_nonneg.mpr (inverse_bounds hs hd hp pl).2)
    linarith only [a,t,e]
  have z : 1 ≤ (1+2*η)*inversePrice s d P := by
    have j : 1-η ≤ inversePrice s d P := by
      linarith only [b,f,small,pow_le_pow_of_le_one hη.le (by linarith : η ≤ 1)
        (by decide : 1 ≤ (2:ℕ))]
    linarith only [mul_le_mul_of_nonneg_left j (by positivity : 0 ≤ 1+2*η),
      mul_nonneg hη.le (show 0 ≤ 1-2*η by linarith)]
  apply le_of_mul_le_mul_left _ pos
  linarith only [e,b,mul_le_mul_of_nonneg_right z g.le]

theorem near_complete (s d : ℕ → ℕ) (P : ℕ → ℝ)
    (hs : ∀ᶠ n in atTop, 1 ≤ s n) (hd : ∀ᶠ n in atTop, 2 ≤ d n)
    (hp : ∀ᶠ n in atTop, 0 < P n ∧ P n < 1)
    (rare : Tendsto (fun n => (s n:ℝ)*d n*(1-P n)) atTop (𝓝 0)) :
    Tendsto (fun n => (priceAt (s n) (d n) (P n)-1) /
      ((s n:ℝ)*((d n:ℝ)-1)*(1-P n))) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let a := min (ε/7) (1/2)
  have p : 0 < a := by unfold a; positivity
  have l : a ≤ ε/7 := min_le_left _ _
  filter_upwards [hs,hd,hp,rare.eventually_lt_const (pow_pos p 2)] with n i j g t
  obtain ⟨v,u⟩ := price_near_one i j g.1 g.2 p (min_le_right _ _) t.le
  unfold principal at v u
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [v,u,l,he]

end FormalResearch.Discrete.Paths.Fan
