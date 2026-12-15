import FormalResearch.Discrete.FanRampStep

/-!
# A uniform compromise between replenishment and clipping

A small fixed weight on the premium floor only loses a constant
over k in the retained fraction. This avoids counting the premium
twice.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P a b : ℝ}
variable {t A θ : ℝ}

theorem ramp_floor (hk : 2 ≤ k) (v : 0 < θ) (l : θ ≤ 1) (z : 0 ≤ A) (u : A ≤ 1) :
    retained k + log θ/k ≤ A + θ*(1-A)^k := by
  let c := exp (log θ / k)
  have f : 0 < (k:ℝ) := by positivity
  have g : c ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (log_nonpos v.le l) f.le)
  have j : c^k = θ := by
    unfold c
    rw [← exp_nat_mul,mul_div_cancel₀ _ f.ne',exp_log v]
  have x := (clip_floor hk (mul_nonneg (exp_pos (log θ/k)).le
    (sub_nonneg.mpr u))).trans (min_le_right _ _)
  rw [mul_pow,j] at x
  have m := mul_le_of_le_one_left z g
  linarith only [x,m,show log θ / k + 1 ≤ c from add_one_le_exp _]

theorem tilted_mix (hk : 2 ≤ k) (v : 0 < θ) (l : θ ≤ 1) (z : 0 ≤ A) (u : A ≤ 1)
    (n : 0 ≤ t) (h : ℕ) :
    retained k + log θ/k + (1-θ)*t^h ≤ θ*(A+(1-A)^k) +
      (1-θ)*(A+(1-A)^(h+1)*t^h) + ((h:ℝ)+1)*t^h*A := by
  have m := tangent zero_le_one (sub_nonneg.mpr u) (h+1)
  rw [one_pow,one_pow,Nat.cast_succ] at m
  have r := mul_le_mul_of_nonneg_right m (mul_nonneg (sub_nonneg.mpr l) (pow_nonneg n h))
  have g : 0 ≤ θ*((h:ℝ)+1)*t^h*A := by positivity
  linarith only [ramp_floor hk v l z u,r,g]

theorem tilted_joint (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (n : 0 ≤ t) (u : t ≤ 1) (v : 0 < θ) (l : θ ≤ 1)
    (h : ℕ) :
    let k := d+h
    starMass d p R * (retained k + log θ/k + (1-θ)*t^h) ≤
      starMass k p R * (1+((h:ℝ)+1)*t^h) + h*(tagCount p P*t^d) := by
  intro k
  let A := baseShare p R P
  have hk : 2 ≤ k := hd.trans (Nat.le_add_right _ _)
  have a := (single_price hd hp pl e).1
  have m := (star_copy_value hd hp pl e).2.1
  have b := (single_price hk hp pl e).1
  obtain ⟨z,r⟩ := base_bounds hp e
  have f := mul_le_of_le_one_left b.le m
  have g := mul_le_mul_of_nonneg_left (base_floor hk hp pl e) a.le
  have c := mul_le_mul_of_nonneg_left (base_retained hk hp pl e) a.le
  have q := refill_normal hd hp pl e n u (rfl : A = _) h
  have w := mul_le_mul_of_nonneg_left (g.trans f) v.le
  have y := mul_le_mul_of_nonneg_left (c.trans f)
    (by positivity : 0 ≤ ((h:ℝ)+1)*t^h)
  have i := mul_le_mul_of_nonneg_left q (sub_nonneg.mpr l)
  have j := zero_le_one.trans (count_ge_one p hp pl.le)
  refine (mul_le_mul_of_nonneg_left (tilted_mix hk v l z.le r n h) a.le).trans ?_
  have o : 0 ≤ θ*h*(tagCount p P*t^d) := by positivity
  unfold A at i
  unfold k at *
  linarith only [w,y,i,o]

end FormalResearch.Discrete.Paths.Fan
