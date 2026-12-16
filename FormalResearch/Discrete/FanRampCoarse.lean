import FormalResearch.Discrete.FanRampContrast

/-!
# A uniform estimate for the exponential part of the price

Use the row-count obstruction for the product of the ratio and
the normalized inverse width. This estimate is useful even for
tables where the ratio is close to one.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P a b : ℝ}
variable {t θ B : ℝ}

def rampScale (B : ℝ) (d h : ℕ) :=
  retained (d+h) + rootWidth B d ^ h

theorem ramp_scale_pos (hd : 2 ≤ d) (B : ℝ) (h : ℕ) :
    0 < rampScale B d h :=
  add_pos (retained_spec (hd.trans (Nat.le_add_right _ _))).1 (pow_pos (exp_pos _) h)

theorem ramp_coarse (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (w : tagCount p P ≤ B) (h : ℕ) :
    let k := d+h
    starContrast p R d k * rootWidth B d ^ h ≤ exp (h*(log (loss k)/k)) := by
  intro k
  have hk : 2 ≤ k := hd.trans (Nat.le_add_right _ _)
  have f := (single_price hk hp pl e).1
  have z := (retained_spec hk).1
  have m := (star_copy_value hk hp pl e).1
  have g : 0 < tagCount p P := zero_lt_one.trans_le (count_ge_one p hp pl.le)
  have t := g.trans_le w
  have j := zero_lt_one.trans_le (loss_ge hk)
  have y : 0 < starContrast p R d k := zero_lt_one.trans_le (jump_bound hd (Nat.le_add_right d h) hp pl e).1
  have i : starContrast p R d k ^ k ≤ (B * loss k)^h := by
    refine (jump_ratio hd (Nat.le_add_right d h) hp pl e).trans ?_
    rw [Nat.add_sub_cancel_left,loss,← div_eq_mul_inv]
    exact pow_le_pow_left₀ (div_pos g f).le (div_le_div₀ t.le w z m) _
  have s := Real.log_le_log (pow_pos y _) i
  rw [log_pow,log_pow,log_mul t.ne' j.ne'] at s
  rw [rootWidth,← log_le_log_iff (mul_pos y (pow_pos (exp_pos _) _)) (exp_pos _),
    log_mul y.ne' (pow_pos (exp_pos _) _).ne',log_pow,log_exp,log_exp]
  have r : 0 < (d:ℝ) := by positivity
  have l : 0 < (k:ℝ) := by positivity
  have u := div_le_div_of_nonneg_left (log_nonneg ((count_ge_one p hp pl.le).trans w)) r
    (by exact_mod_cast Nat.le_add_right d h : (d:ℝ) ≤ k)
  have q : log (starContrast p R d k) ≤ h*((log B + log (loss k))/k) := by
    rw [← mul_div_assoc,le_div_iff₀ l,mul_comm]
    exact s
  rw [add_div] at q
  linarith only [q,mul_le_mul_of_nonneg_left u (Nat.cast_nonneg h : (0:ℝ) ≤ h)]

theorem ramp_algebra {x c a L G E D l M H : ℝ}
    (v : 0 ≤ a) (z : 0 ≤ c) (u : x ≤ L) (g : x*a ≤ G)
    (w : x*(c+l+D*a) ≤ 1+H*a+E) (r : l ≤ 0) (t : 0 ≤ θ)
    (i : D ≤ 1) (j : H ≤ θ*M) :
    x*(c+a) ≤ max (M*c+G) (1+E-l*L+(θ+(1-D))*G) := by
  rcases le_total x M with h|h
  · rw [mul_add]
    exact le_max_of_le_left (add_le_add (mul_le_mul_of_nonneg_right h z) g)
  apply le_max_of_le_right
  have b := mul_le_mul_of_nonneg_right (j.trans (mul_le_mul_of_nonneg_left h t)) v
  have m := mul_le_mul_of_nonneg_left g (add_nonneg t (sub_nonneg.mpr i))
  have p := mul_le_mul_of_nonneg_left u (neg_nonneg.mpr r)
  linarith only [b,m,p,w]

end FormalResearch.Discrete.Paths.Fan
