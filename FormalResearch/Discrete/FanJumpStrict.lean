import FormalResearch.Discrete.FanJumpTrial

/-!
# The universal clipping loss is never reached at positive density

The strictness is pointwise in the density. A compact minimization
gives it for every relation, without a support-size assumption.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P a b : ℝ}
variable {q : ℝ}

theorem retained_strict (hd : 2 ≤ d) : retained d < 1 := by
  obtain ⟨x,y,_⟩ := corner_spec hd
  have a : corner d ^ d ≤ corner d ^ 2 := pow_le_pow_of_le_one x.le y.le hd
  have b := mul_lt_of_lt_one_right x y
  unfold retained
  linarith only [a,b]

theorem or_strict (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1) (x : 0 ≤ q) (y : q ≤ 1) :
    retained d < orCost d P q := by
  have f := retained_strict hd
  let a := universalShare P q
  obtain ⟨z,l,e⟩ := share_spec hp pl x y
  have b : a/P = 1-(1-a)*q := by
    rw [div_eq_iff hp.ne']
    linarith only [e]
  have u : a ≤ P := le_trans (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr l) (mul_nonneg hp.le x))) e.le
  have r : retained d ≤ 1-q+q^d := by
    linarith only [(clip_floor hd x).trans (min_le_right _ _)]
  change retained d < a/P + min (q^d) ((1-a)/P * q^d)
  rw [b,add_min]
  rcases x.eq_or_lt with g|g
  · rw [← g,zero_pow (by omega : d ≠ 0)]
    simpa using f
  apply lt_min
  · rcases y.eq_or_lt with j|j
    · rw [j,one_pow,mul_one]; linarith
    have v : 0 < a := div_pos (sub_pos.mpr (mul_lt_of_lt_one_right hp j))
      (sub_pos.mpr ((mul_le_of_le_one_right hp.le y).trans_lt pl))
    linarith only [r,mul_pos v g]
  have v := sub_pos.mpr (u.trans_lt pl)
  have w : 1-a < (1-a)/P :=
    (lt_div_iff₀ hp).mpr (mul_lt_of_lt_one_right v pl)
  have m : q^d ≤ q := by
    simpa using pow_le_pow_of_le_one x y (by omega : 1 ≤ d)
  linarith only [r,mul_lt_mul_of_pos_right w (pow_pos g d),mul_le_mul_of_nonneg_left m z]

theorem all_prices_strict (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) : retained d < starMass d p R := by
  obtain ⟨q,hq,a⟩ := (exact_star hd hp pl).1.1
  have z := (or_strict hd hp pl hq.1 hq.2).trans_eq a
  refine z.trans_le (inverse_feasible ((retained_spec hd).1.trans z) ?_)
  exact star_sufficient (Fan.one_copy (show 0 < d by omega))
    (by rw [copies_active]; exact hd) hp pl ((retained_spec hd).1.trans z)
    (by rw [copies_active]; exact test_star hd hp pl) p R e

theorem jump_strict (hd : 2 ≤ d) (hk : 2 ≤ k) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) : starContrast p R d k < loss k := by
  rw [contrast_retained hd hk hp pl e,loss,← one_div]
  exact (div_le_div_of_nonneg_right (star_copy_value hd hp pl e).2.1
    (single_price hk hp pl e).1.le).trans_lt
    (one_div_lt_one_div_of_lt (retained_spec hk).1 (all_prices_strict hk hp pl e))

end FormalResearch.Discrete.Paths.Fan
