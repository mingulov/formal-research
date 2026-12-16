import FormalResearch.Discrete.FanWideSmall

/-!
# Uniform upper asymptotics over all sizes and all gaps

The final degree alone tends to infinity. The starting degree
can stay fixed, grow with it, or be one less. All finite product
priors and all nondegenerate Boolean relations are covered.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P a b : ℝ}
variable {m θ y : ℝ}

theorem wide_upper (u : 1 < y) :
    ∀ᶠ k : ℕ in atTop, ∀ {d : ℕ} {V : Type} [Fintype V] {p : Fin 2 → Law V}
      {R : (Fin 2 → V) → Prop} {P m : ℝ}, 2 ≤ d → d < k → 0 < P → P < 1 →
      Paths.density p R = P → (Fintype.card V:ℝ) ≤ m+1 → 1 ≤ m →
      starContrast p R d k < y * wideModel m d k := by
  let θ := min (1/4) ((y-1)/8)
  have v : 0 < θ := lt_min (by norm_num) (by linarith)
  have f : θ ≤ 1/4 := min_le_left _ _
  have g : θ ≤ (y-1)/8 := min_le_right _ _
  have l : θ < 1 := by linarith
  have b : (1+θ)^2 < y := by nlinarith
  have c : θ+(1+θ)/(1-θ) < y := by
    have r : (1+θ)/(1-θ) ≤ 1+3*θ := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith only [v,f]
    linarith
  let K := (1+θ)*(1/θ^2)
  have k₀ : 1 ≤ K := one_le_mul_of_one_le_of_one_le
    (by linarith) ((one_le_div (by positivity)).mpr (pow_le_one₀ v.le l.le))
  let δ := log (1+θ) / log (2/θ)
  have z : 0 < log (2/θ) := log_pos ((one_lt_div v).mpr (by linarith))
  have j : 0 < δ := div_pos (log_pos (by linarith)) z
  have o : δ*log (2/θ) ≤ log (1+θ) := (div_mul_cancel₀ _ z.ne').le
  have a := Tendsto.const_mul_atTop v growth_unbounded
  have r := tendsto_exp_atTop.comp (Tendsto.const_mul_atTop j (tendsto_log_atTop.comp a))
  have x := loss_tiny.const_mul (-log θ)
  rw [mul_zero] at x
  filter_upwards [a.eventually_ge_atTop K,r.eventually_ge_atTop K,x.eventually_lt_const v]
    with k i h e'
  intro d V _ p R P m hd hk hp pl e s t
  have w := wide_model_pos t hd hk
  rcases lt_or_ge (wideModel m d k) (1/θ^2) with l'|l'
  · have j' : (1+θ)*wideModel m d k < K :=
      mul_lt_mul_of_pos_left l' (by positivity)
    exact (wide_small hd hk hp pl e s t v l o k₀ i h j').trans_lt
      (mul_lt_mul_of_pos_right b w)
  have m' : 1/θ ≤ θ*wideModel m d k := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left l' v.le)
    field_simp
  refine (wide_additive hd hk hp pl e s t v l e'.le).trans_lt ?_
  refine lt_of_le_of_lt (add_le_add_left m' _) ?_
  rw [← add_mul]
  exact mul_lt_mul_of_pos_right c w

end FormalResearch.Discrete.Paths.Fan
