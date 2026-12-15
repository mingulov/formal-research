import FormalResearch.Discrete.FanDualRight
import FormalResearch.Discrete.FanDualLeft
import FormalResearch.Discrete.FanLeading

/-!
# Charging mixed pins

The least-degree event constrains every free earlier slot. Its
probability absorbs the entire product of later boosts, even if
all pinned labels happen to coincide.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}

variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}
variable (hs : 2 ≤ U.card) (hd : 2 ≤ J.card) (hp : 0 < Paths.density p R) (pl : Paths.density p R < 1)


theorem boost_cancel (d k s j n : ℕ) (hd : 2 ≤ d) (hk : k ≤ d) (hs : n+j = s)
    (hp : 0 < P) (pl : P ≤ 1) (hx : 0 ≤ x) (xu : x ≤ 1) :
    P^j * x^n * boosted s d P x ^ k ≤ 1 := by
  let a := max P x
  have p := boosted_one s d hp pl xu
  have g : P^j * x^n ≤ a^s :=
    (mul_le_mul (pow_le_pow_left₀ hp.le (le_max_left P x) j)
      (pow_le_pow_left₀ hx (le_max_right P x) n) (by positivity) (by positivity)).trans_eq (by
        rw [← pow_add,Nat.add_comm,hs])
  refine (mul_le_mul g (pow_le_pow_right₀ p hk) (by positivity) (by unfold a; positivity)).trans_eq ?_
  rw [(boosted_price s hd hp x).2]
  exact mul_inv_cancel₀ (by unfold a; positivity)

include hs hd hp pl in
theorem active_slice (T : Scope 2 I) (a : Assignment 2 I V) {i : I} (hi : i ∈ T 0 ∩ J)
    (low : ∀ j ∈ T 0 ∩ J, column p R (a 0 i) ≤ column p R (a 0 j)) :
    normalPair p R U J.card * (Paths.density p R ^ (U.card*(T 0 ∩ J).card) *
      (samplerPair U hd hp).mass (pin T a)) ≤
      (rear p R U.card J.card (a 0 i) ^ (T 0 ∩ J).card * (iid I (p 0)).mass (onSet (T 0) (a 0))) *
        (column p R (a 0 i)^(U \ T 1).card * (iid I (p 1)).mass (onSet (T 1) (a 1))) := by
  have z := mul_nonneg (pow_nonneg (boosted_price U.card hd hp (column p R (a 0 i))).1.le
    (T 0 ∩ J).card) ((iid I (p 0)).mass_nonneg (onSet (T 0) (a 0)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (earlier_slice p R U (T 1) (a 1) (a 0 i)) z)
  conv_lhs => rw [samplerPair,joint_pin,Law.av,mul_sum,mul_sum]
  conv_rhs => rhs; rw [Law.mass,Law.av]
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  by_cases e : onSet (T 1) (a 1) x
  · have g := active_atoms hs hd hp pl (T 0) x (a 0) hi low
    simp only [e,and_true,↓reduceIte]
    refine g.trans_eq ?_
    by_cases h : common R U x (a 0 i) <;> simp only [h,↓reduceIte,rear] <;> ring
  · simp [e]

include hs hd hp pl in
theorem pair_right (T : Scope 2 I) (a : Assignment 2 I V) (ne : 1 ≤ (T 0 ∩ J).card) :
    (1-gapAt U.card J.card (Paths.density p R)) *
      (Paths.density p R ^ (U.card*(T 0 ∩ J).card + (T 1 ∩ U).card) *
      (samplerPair U hd hp).mass (pin T a)) ≤ (Paths.prior p).mass (pin T a) := by
  obtain ⟨i,hi,low⟩ := exists_min_image (T 0 ∩ J) (fun j => column p R (a 0 j)) (card_pos.mp ne)
  have z := (mul_le_mul_of_nonneg_right (normalPair_lower hs hd hp pl)
    (mul_nonneg (pow_nonneg hp.le _) (Law.mass_nonneg _ _))).trans (active_slice hs hd hp pl T a hi low)
  have g := mul_le_mul_of_nonneg_left z (pow_nonneg hp.le (T 1 ∩ U).card)
  have f := boost_cancel J.card (T 0 ∩ J).card U.card (T 1 ∩ U).card (U \ T 1).card
    hd (card_le_card inter_subset_right) (by rw [inter_comm,card_sdiff_add_card_inter])
    hp pl.le (show 0 ≤ column p R (a 0 i) from Law.mass_nonneg _ _) (Law.mass_one _ _)
  have w := mul_le_mul_of_nonneg_right f (mul_nonneg
    ((iid I (p 1)).mass_nonneg (onSet (T 1) (a 1))) ((iid I (p 0)).mass_nonneg (onSet (T 0) (a 0))))
  rw [pow_add,split_prior]
  unfold rear at g
  linarith only [g,w]

end FormalResearch.Discrete.Paths.Fan
