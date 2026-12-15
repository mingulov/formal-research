import FormalResearch.Discrete.FanDualLaw

/-!
# Pins avoiding active later slots

Isolated later positions stay at their prior weights. The full
earlier normalizer must cover a partial earlier observation.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}

variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}
variable (hs : 2 ≤ U.card) (hd : 2 ≤ J.card) (hp : 0 < Paths.density p R) (pl : Paths.density p R < 1)


include hs hd hp pl in
theorem earlier_charge (S : Finset I) (a : I → V) :
    (1-gapAt U.card J.card (Paths.density p R)) *
      (Paths.density p R ^ (S ∩ U).card * (firstPair U hd hp).mass (onSet S a)) ≤
      (iid I (p 1)).mass (onSet S a) := by
  let L := iid I (p 1)
  let A := anchored p R U.card U.card
  have pos : 0 < A := zero_lt_one.trans_le (anchoring _ hp)
  have g : normalPair p R U J.card * (firstPair U hd hp).mass (onSet S a) ≤
      L.av (fun x => if onSet S a x then early p R U x else 0) := by
    rw [Law.mass,Law.av,mul_sum]
    apply sum_le_sum
    intro x _
    by_cases b : onSet S a x
    · simp only [b,↓reduceIte,mul_one]
      rw [first_atom hs hd hp pl]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (L.nn x)
    · simp [b]
  have r := (mul_le_mul_of_nonneg_right (normalPair_bound hs hd hp)
    ((firstPair U hd hp).mass_nonneg (onSet S a))).trans g
  have t := (mul_le_mul_of_nonneg_left r (pow_nonneg hp.le (S ∩ U).card)).trans
    (sliced_score U hp S a)
  have w := t.trans (mul_le_mul_of_nonneg_right
    (short_anchor hs (card_le_card sdiff_subset) hp) (L.mass_nonneg _))
  apply le_of_mul_le_mul_left _ pos
  convert w using 1
  unfold A
  ring

include hd hp in
theorem isolated_mass (U S : Finset I) (a x : I → V) (ne : (S ∩ J).card = 0) :
    (otherPair U hd hp x).mass (onSet S a) = (iid I (p 0)).mass (onSet S a) := by
  rw [otherPair,iid,onSet_prob,onSet_prob]
  apply prod_congr rfl
  intro i hi
  rw [if_neg (show i ∉ J from fun h => by
    have e := card_pos.mpr (show (S ∩ J).Nonempty from ⟨i,mem_inter.mpr ⟨hi,h⟩⟩);omega)]

include hs hd hp pl in
theorem pair_left (T : Scope 2 I) (a : Assignment 2 I V) (e : (T 0 ∩ J).card = 0) :
    (1-gapAt U.card J.card (Paths.density p R)) * (Paths.density p R ^ (T 1 ∩ U).card *
      (samplerPair U hd hp).mass (pin T a)) ≤ (Paths.prior p).mass (pin T a) := by
  let Z := (iid I (p 0)).mass (onSet (T 0) (a 0))
  have g : (samplerPair U hd hp).mass (pin T a) ≤
      Z * (firstPair U hd hp).mass (onSet (T 1) (a 1)) := by
    conv_lhs => rw [← one_mul ((samplerPair U hd hp).mass _)]
    refine joint_conditional _ _ T a (fun x _ => ?_)
    rw [one_mul,isolated_mass hd hp U _ _ _ e]
  have f := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g
    (pow_nonneg hp.le (T 1 ∩ U).card)) (sub_pos.mpr (gap_small hs hd hp pl)).le
  rw [split_prior]
  exact f.trans (by
    rw [mul_left_comm (Paths.density p R ^ _),mul_left_comm,mul_comm Z]
    exact mul_le_mul_of_nonneg_right (earlier_charge hs hd hp pl _ _) (Law.mass_nonneg _ _))

end FormalResearch.Discrete.Paths.Fan
