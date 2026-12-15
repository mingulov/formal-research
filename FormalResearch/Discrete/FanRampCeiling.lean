import FormalResearch.Discrete.FanRampCoarse

/-!
# A ceiling that is independent of the alphabet

Large ratios absorb the residual exponential term; for bounded
ratios the clipping part of the target becomes negligible.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P a b : ℝ}
variable {θ B : ℝ}

def rampCeiling (θ : ℝ) (d h : ℕ) :=
  let k := d+h
  let G := exp (h*(log (loss k)/k))
  max (((h:ℝ)+1)/θ*retained k+G)
    (1+((h:ℝ)-log θ)*(loss k/k) + (θ+(1-(1-θ)*rootWidth k d ^ h))*G)

theorem ramp_ceiling (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (v : 0 < θ) (l : θ ≤ 1) (w : tagCount p P ≤ B) (h : ℕ) :
    starContrast p R d (d+h) * rampScale B d h ≤ rampCeiling θ d h := by
  let k := d+h
  have hk : 2 ≤ k := hd.trans (Nat.le_add_right _ _)
  have f : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  obtain ⟨z,r⟩ := root_width_bounds d f
  have i := (jump_bound hd (Nat.le_add_right d h) hp pl e).2.1
  have j := ramp_coarse hd hp pl e w h
  have m := ramp_contrast hd hp pl e v l w h
  have y : (1-θ)*rootWidth k d ^ h ≤ 1 :=
    (mul_le_of_le_one_left (pow_nonneg z.le _) (sub_le_self 1 v.le)).trans
      (pow_le_one₀ z.le r)
  have x := ramp_algebra (pow_nonneg (exp_pos _).le _) (retained_spec hk).1.le i j m
    (div_nonpos_of_nonpos_of_nonneg (log_nonpos v.le l) (Nat.cast_nonneg _)) v.le
    y (le_of_eq (mul_div_cancel₀ ((h:ℝ)+1) v.ne').symm)
  refine x.trans_eq ?_
  unfold rampCeiling
  dsimp only
  congr 2
  ring

theorem ramp_retained : Tendsto retained atTop (𝓝 0) := by
  exact growth_unbounded.inv_tendsto_atTop.congr fun k => by simp [loss]

theorem ramp_shift (h : ℕ) :
    Tendsto (fun d : ℕ => rootWidth (d+h:ℕ) d) atTop (𝓝 1) := by
  have g : Tendsto (fun d : ℕ => log d/d) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have u := (tendsto_const_nhds (x:=(h:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have a := (continuous_exp.tendsto _).comp
    (((g.comp (tendsto_add_atTop_nat h)).mul (u.const_add 1)).neg)
  rw [zero_mul,neg_zero,exp_zero] at a
  apply a.congr'
  filter_upwards [eventually_gt_atTop 0] with d hd
  dsimp only [Function.comp_apply,rootWidth]
  rw [Nat.cast_add]
  field_simp

theorem ramp_ceiling_limit (v : 0 < θ) (h : ℕ) :
    Tendsto (fun d => rampCeiling θ d h) atTop (𝓝 (1+2*θ)) := by
  have m := tendsto_add_atTop_nat h
  have g := (continuous_exp.tendsto _).comp ((jump_log_small.comp m).const_mul (h:ℝ))
  have f := ((ramp_retained.comp m).const_mul (((h:ℝ)+1)/θ)).add g
  have r := ((loss_tiny.comp m).const_mul ((h:ℝ)-log θ)).const_add 1
  have y := (((((ramp_shift h).pow h).const_mul (1-θ)).const_sub 1).const_add θ).mul g
  have t := f.max (r.add y)
  simp only [mul_zero,zero_add,exp_zero,add_zero,one_pow,mul_one] at t
  rw [show 1-(1-θ)=θ by ring,max_eq_right (by linarith : 1 ≤ 1+(θ+θ)),← two_mul] at t
  exact t

end FormalResearch.Discrete.Paths.Fan
