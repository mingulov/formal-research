import FormalResearch.Discrete.FanRampTest

/-!
# Uniform lower bound by a relation with unit starting price

The relation can depend on the degree and width. Its price at the
starting degree is exactly one, not merely tending to one.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {x : ℝ} {d h : ℕ}

theorem ramp_corner : Tendsto corner atTop (𝓝 1) := by
  have a := ramp_retained.const_sub 1
  rw [sub_zero] at a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' a tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with k hk
    unfold retained
    linarith only [pow_nonneg (corner_spec hk).1.le k]
  filter_upwards [eventually_ge_atTop 2] with k hk
  exact (corner_spec hk).2.1.le

theorem ramp_main_limit (h : ℕ) :
    Tendsto (fun d : ℕ => corner (d+h)-1/(d+h:ℕ)) atTop (𝓝 1) := by
  have j := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  have g := (ramp_corner.sub j).comp (tendsto_add_atTop_nat h)
  rw [sub_zero] at g
  exact g

theorem ramp_near_limit (h : ℕ) : Tendsto (fun d => rampNear d h) atTop (𝓝 1) := by
  have a := ((ramp_main_limit h).mul ((ramp_shift h).pow 3)).pow h
  rw [one_pow,one_mul,one_pow] at a
  exact a

theorem ramp_error_limit (h : ℕ) : Tendsto (fun d => rampError d h) atTop (𝓝 1) := by
  have a := (((ramp_shift h).inv₀ one_ne_zero).pow 3).pow h
  have b := (loss_tiny.comp (tendsto_add_atTop_nat h)).const_mul ((h:ℝ)+2)
  have f := a.add b
  simp only [inv_one,one_pow,mul_zero,add_zero] at f
  exact f

theorem ramp_free (h : ℕ) (g : 0 ≤ x) (v : x < 1) :
    ∀ᶠ d : ℕ in atTop, ∀ (V : Type) [Fintype V] [Nontrivial V],
      FreeJump V d (d+h) (x/rampScale (Fintype.card V) d h) := by
  have j := (tendsto_const_nhds (x:=(3:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  have f := (j.comp (tendsto_add_atTop_nat h)).const_sub 1
  have a := (ramp_error_limit h).const_mul x
  rw [sub_zero] at f
  rw [mul_one] at a
  filter_upwards [eventually_ge_atTop 3,(ramp_near_limit h).eventually (lt_mem_nhds v),
    (ramp_main_limit h).eventually (lt_mem_nhds zero_lt_one),a.eventually_lt f v]
    with d hd t p l
  exact fun V _ _ => ramp_trial V hd h g t p.le l

theorem ramp_caps (t : 0 < h) (g : 0 ≤ x) (v : x < 1) :
    ∀ᶠ d : ℕ in atTop, ∀ (V : Type) [Fintype V] [Nontrivial V],
      ∃ R : (Fin 2 → V) → Prop, 0 < Paths.density (uniformPair V) R ∧
        Paths.density (uniformPair V) R < 1 ∧
        (∀ j, 1 ≤ j → j ≤ d → Atomic (starCopies 1 j) (uniformPair V) R 1) ∧
        ¬ Atomic (starCopies 1 (d+h)) (uniformPair V) R
          (x/rampScale (Fintype.card V) d h) := by
  filter_upwards [eventually_ge_atTop 2,ramp_free h g v] with d hd f
  exact fun V _ _ => free_jump_caps hd (Nat.lt_add_of_pos_right t) (f V)

end FormalResearch.Discrete.Paths.Fan
