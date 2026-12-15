import FormalResearch.Discrete.FanWideOpt

/-!
# A uniform estimate for large jumps

The high-atom share is controlled by a weighted clipping floor.
The cost of losing or refilling those atoms is additive once
the sought model becomes large.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P a b : ℝ}
variable {m θ A B X Y U T c : ℝ}

theorem wide_absorb (z : 0 ≤ T) (l : θ < 1)
    (u : A ≤ θ) (g : A ≤ B) (w : 0 < B) (y : 0 ≤ Y)
    (f : A+θ*B ≥ (1-θ)*c) (b : A+(1-A)*T ≤ B)
    (i : X ≤ A+U) (j : U ≤ Y*(c+T)) :
    X/B ≤ 1 + ((1+θ)/(1-θ))*Y := by
  have r := sub_pos.mpr l
  have a : (1-θ)*(c+T) ≤ (1+θ)*B := by
    linarith only [f,b,mul_le_mul_of_nonneg_right u z]
  rw [div_le_iff₀ w,add_mul,one_mul]
  refine i.trans (add_le_add g (j.trans ?_))
  rw [mul_right_comm _ Y B,mul_comm _ Y]
  apply mul_le_mul_of_nonneg_left _ y
  rw [div_mul_eq_mul_div,le_div_iff₀ r,mul_comm (c+T)]
  exact a

theorem wide_additive (hd : 2 ≤ d) (hk : d < k) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (s : (Fintype.card V:ℝ) ≤ m+1) (t : 1 ≤ m)
    (v : 0 < θ) (l : θ < 1) (r : -log θ * (loss k/k) ≤ θ) :
    starContrast p R d k ≤ 1/θ + ((1+θ)/(1-θ))*wideModel m d k := by
  let A := baseShare p R P
  have a := hd.trans hk.le
  have w := (single_price a hp pl e).1
  have z : A ≤ starMass k p R := base_retained a hp pl e
  have y := wide_model_pos t hd hk
  have g := sub_pos.mpr l
  rw [contrast_retained hd a hp pl e]
  rcases le_or_gt θ A with j|j
  · exact (div_le_div₀ zero_le_one (star_copy_value hd hp pl e).2.1 v (j.trans z)).trans
      (le_add_of_nonneg_right (by positivity))
  obtain ⟨q,n,_,c,b,m₀⟩ := wide_reduce hd hk hp pl e s t
  have f := (retained_spec a).1
  have u := wide_opt t hd hk n c
  rw [div_le_iff₀ (by positivity)] at u
  have i : (1-θ)*retained k ≤ retained k + log θ/k := by
    have r' := mul_le_mul_of_nonneg_right r f.le
    rw [mul_assoc,loss,div_mul_eq_mul_div,inv_mul_cancel₀ f.ne',one_div,
      ← div_eq_mul_inv,neg_div] at r'
    linarith only [r']
  obtain ⟨p₀,l₀⟩ := base_bounds hp e
  have o := ramp_floor a v l.le p₀.le l₀
  have F := mul_le_mul_of_nonneg_left (base_floor a hp pl e) v.le
  have G : A+θ*starMass k p R ≥ (1-θ)*retained k := by
    unfold A
    linarith only [i,o,F,mul_nonneg v.le p₀.le]
  exact (wide_absorb (by positivity) l j.le z w y.le G m₀ b u).trans
    (add_le_add_left ((one_le_div v).mpr l.le) _)

end FormalResearch.Discrete.Paths.Fan
