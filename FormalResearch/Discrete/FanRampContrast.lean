import FormalResearch.Discrete.FanRampClip

/-!
# A finite two-scale upper estimate

The parameter B is any upper bound on the effective row count.
Neither uniform priors nor a square table are required.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P a b : ℝ}
variable {t θ B : ℝ}

theorem tilted_contrast (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (n : 0 ≤ t) (u : t ≤ 1) (v : 0 < θ) (l : θ ≤ 1)
    (w : tagCount p P ≤ B) (h : ℕ) :
    let k := d+h
    starContrast p R d k * (retained k + log θ/k + (1-θ)*t^h) ≤
      1+((h:ℝ)+1)*t^h + h*(B*t^d)*loss k := by
  intro k
  have hk : 2 ≤ k := hd.trans (Nat.le_add_right _ _)
  have f := (single_price hk hp pl e).1
  have z := (retained_spec hk).1
  have m := (star_copy_value hk hp pl e).1
  have g : 0 ≤ tagCount p P := zero_le_one.trans (count_ge_one p hp pl.le)
  rw [contrast_retained hd hk hp pl e,div_mul_eq_mul_div,loss,← div_eq_mul_inv]
  refine (div_le_div_of_nonneg_right (tilted_joint hd hp pl e n u v l h) f.le).trans ?_
  rw [add_div,mul_div_cancel_left₀ _ f.ne']
  have i := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w (pow_nonneg n d))
    (Nat.cast_nonneg h : (0:ℝ) ≤ h)
  exact add_le_add_right (div_le_div₀ (by have a := g.trans w; positivity) i z m) _

def rootWidth (B : ℝ) (d : ℕ) := exp (-(log B / d))

theorem root_width_power (hd : 2 ≤ d) (u : 0 < B) :
    rootWidth B d ^ d = B⁻¹ := by
  rw [rootWidth,← exp_nat_mul,mul_neg,mul_div_cancel₀ _ (by positivity : (d:ℝ) ≠ 0),
    exp_neg,exp_log u]

theorem root_width_bounds (d : ℕ) (u : 1 ≤ B) :
    0 < rootWidth B d ∧ rootWidth B d ≤ 1 :=
  ⟨exp_pos _,exp_le_one_iff.mpr (neg_nonpos.mpr
    (div_nonneg (log_nonneg u) (Nat.cast_nonneg _)))⟩

theorem ramp_contrast (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (v : 0 < θ) (l : θ ≤ 1)
    (w : tagCount p P ≤ B) (h : ℕ) :
    let k := d+h
    let x := starContrast p R d k
    let a := rootWidth B d ^ h
    x * (retained k + log θ/k + (1-θ)*rootWidth k d ^ h * a) ≤
      1+((h:ℝ)+1)*a + h*(loss k/k) := by
  intro k x a
  have hk : 2 ≤ k := hd.trans (Nat.le_add_right _ _)
  have z := (count_ge_one p hp pl.le).trans w
  have g : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  obtain ⟨r,s⟩ := root_width_bounds d z
  obtain ⟨b,c⟩ := root_width_bounds d g
  have i := tilted_contrast hd hp pl e (mul_pos b r).le
    ((mul_le_of_le_one_left r.le c).trans s) v l w h
  have f : B*(rootWidth k d*rootWidth B d)^d = (k:ℝ)⁻¹ := by
    rw [mul_pow,root_width_power hd (zero_lt_one.trans_le g),
      root_width_power hd (zero_lt_one.trans_le z),mul_left_comm,
      mul_inv_cancel₀ (zero_lt_one.trans_le z).ne',mul_one]
  dsimp only at i
  rw [f,mul_pow,← mul_assoc (1-θ),mul_right_comm _ _ (loss (d+h)),← div_eq_mul_inv,
    mul_div_assoc] at i
  exact i.trans (add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (pow_nonneg r.le _)
      (pow_le_one₀ b.le c)) (by positivity)) _) _)

end FormalResearch.Discrete.Paths.Fan
