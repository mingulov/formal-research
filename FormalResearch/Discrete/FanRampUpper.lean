import FormalResearch.Discrete.FanRampCeiling

/-!
# Uniform upper bound for arbitrary product priors

No hypothesis on the rate, convergence or monotonicity of the
width. One degree threshold works for all finite alphabets.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P a b : ℝ}
variable {θ B y : ℝ}

theorem ramp_upper (h : ℕ) (u : 1 < y) :
    ∀ᶠ d : ℕ in atTop, ∀ {V : Type} [Fintype V] {p : Fin 2 → Law V}
      {R : (Fin 2 → V) → Prop} {P B : ℝ}, 0 < P → P < 1 → Paths.density p R = P →
      tagCount p P ≤ B → starContrast p R d (d+h) * rampScale B d h < y := by
  let θ := min 1 ((y-1)/4)
  have v : 0 < θ := lt_min zero_lt_one (by linarith)
  have l : 1+2*θ < y := by
    have r : θ ≤ (y-1)/4 := min_le_right _ _
    linarith
  filter_upwards [eventually_ge_atTop 2,(ramp_ceiling_limit v h).eventually_lt_const l]
    with d hd t
  intro V _ p R P B hp pl e w
  exact (ramp_ceiling hd hp pl e v (min_le_left _ _) w h).trans_lt t

theorem ramp_peak_upper (h : ℕ) (u : 1 < y) :
    ∀ᶠ d : ℕ in atTop, ∀ (V : Type) [Fintype V] [Nontrivial V],
      peakRatio V d (d+h) * rampScale (Fintype.card V) d h < y := by
  filter_upwards [ramp_upper h u] with d t
  intro V _ _
  obtain ⟨R,a,b,l⟩ := (peak_attained V d (d+h)).1
  rw [← l]
  exact t a b rfl ((tag_count_cap _ _).trans (min_le_left _ _))

end FormalResearch.Discrete.Paths.Fan
