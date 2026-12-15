import FormalResearch.Discrete.FanJumpRoot

/-!
# An alphabet-size obstruction to jumps

The universal loss, the alphabet size and the reciprocal density
control every finite difference, including on arbitrary priors.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P a b : ℝ}

theorem jump_ratio (hd : 2 ≤ d) (hk : d ≤ k) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) :
    starContrast p R d k ^ k ≤ (tagCount p P/starMass k p R)^(k-d) := by
  let A := starMass d p R
  let B := starMass k p R
  let M := tagCount p P
  have y : 0 < B := (single_price (hd.trans hk) hp pl e).1
  have m : 0 < M := zero_lt_one.trans_le (count_ge_one p hp pl.le)
  rw [contrast_retained hd (hd.trans hk) hp pl e]
  change (A/B)^k ≤ (M/B)^(k-d)
  apply le_of_mul_le_mul_right _ (pow_pos (div_pos y m) k)
  rw [← mul_pow,div_mul_div_cancel₀ y.ne',← inv_div B M,inv_pow,
    show (B/M)^k = (B/M)^(k-d)*(B/M)^d from by rw [← pow_add,Nat.sub_add_cancel hk],
    ← mul_assoc,inv_mul_cancel₀ (pow_pos (div_pos y m) _).ne',one_mul]
  exact jump_root hd hk hp pl e

theorem jump_bound (hd : 2 ≤ d) (hk : d ≤ k) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) :
    1 ≤ starContrast p R d k ∧ starContrast p R d k ≤ loss k ∧
    starContrast p R d k ^ k ≤ (min (Fintype.card V:ℝ) P⁻¹ * loss k)^(k-d) := by
  have w := hd.trans hk
  have b := (single_price w hp pl e).1
  have y := (retained_spec w).1
  have l := (star_copy_value w hp pl e).1
  have a : 0 ≤ tagCount p P := zero_le_one.trans (count_ge_one p hp pl.le)
  refine ⟨?_,?_,(jump_ratio hd hk hp pl e).trans ?_⟩
  · rw [contrast_retained hd w hp pl e,one_le_div b]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (star_difference hd hk hp pl e).1 hp)
  · rw [contrast_retained hd w hp pl e,loss,← one_div]
    exact div_le_div₀ zero_le_one (star_copy_value hd hp pl e).2.1 y l
  rw [loss,← div_eq_mul_inv]
  exact pow_le_pow_left₀ (div_nonneg a b.le)
    (div_le_div₀ (a.trans (tag_count_cap p P)) (tag_count_cap p P) y l) _

end FormalResearch.Discrete.Paths.Fan
