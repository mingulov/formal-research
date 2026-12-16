import FormalResearch.Discrete.FanDualLaw

/-!
# A least-degree pinned column

For a nonempty active later pin, keep one compatibility event on
the entire earlier tuple. All other weights are dominated by the
weight of this least-degree column.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}

variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}
variable (hs : 2 ≤ U.card) (hd : 2 ≤ J.card) (hp : 0 < Paths.density p R) (pl : Paths.density p R < 1)


include hd hp in
theorem boosted_atoms (U S : Finset I) (x b : I → V) (pos : 0 < late p R U J.card x)
    (y : V) (low : ∀ i ∈ S ∩ J, column p R y ≤ column p R (b i)) :
    (Paths.density p R ^ U.card * late p R U J.card x)^(S ∩ J).card *
      (otherPair U hd hp x).mass (onSet S b) ≤
      rear p R U.card J.card y ^ (S ∩ J).card * (iid I (p 0)).mass (onSet S b) := by
  have g (a : ℝ) : a^(S ∩ J).card = ∏ j ∈ S, if j ∈ J then a else 1 := by
    rw [prod_ite_mem]
    simp
  rw [otherPair,iid,onSet_prob,onSet_prob,g,g,← prod_mul_distrib,← prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro j _
    apply mul_nonneg _ (Law.nn _ _)
    split <;> positivity
  intro j hj
  by_cases e : j ∈ J
  · simp only [e,↓reduceIte,next_atom hd hp U pos]
    split
    · exact mul_le_mul_of_nonneg_right
        (boosted_anti _ _ hp (low j (mem_inter.mpr ⟨hj,e⟩))) (Law.nn _ _)
    · exact mul_nonneg (boosted_price _ hd hp _).1.le (Law.nn _ _)
  · simp [e]

include hd hp in
theorem must_fit (U S : Finset I) (x b : I → V) (pos : 0 < late p R U J.card x)
    {i : I} (hi : i ∈ S ∩ J) (bad : ¬ common R U x (b i)) :
    (otherPair U hd hp x).mass (onSet S b) = 0 := by
  rw [otherPair,onSet_prob]
  apply prod_eq_zero (mem_inter.mp hi).1
  rw [if_pos (mem_inter.mp hi).2]
  have z := next_atom hd hp U pos (b i)
  rw [if_neg bad] at z
  exact (mul_eq_zero.mp z).resolve_left (mul_pos (pow_pos hp _) pos).ne'

include hp in
omit [Fintype I] [DecidableEq I] in
theorem loadPair_le (U : Finset I) (a : 1 ≤ k) (b : k ≤ d)
    (x : I → V) (pos : 0 < late p R U d x) :
    loadPair p R U d x ≤ late p R U d x ^ k := by
  refine le_trans (min_le_min (early_late hp U d x) le_rfl) ?_
  exact clip_le pos.le a b

include hs hd hp pl in
theorem active_atoms (S : Finset I) (x b : I → V) {i : I} (hi : i ∈ S ∩ J)
    (low : ∀ j ∈ S ∩ J, column p R (b i) ≤ column p R (b j)) :
    normalPair p R U J.card * (Paths.density p R ^ (U.card*(S ∩ J).card) *
      ((firstPair U hd hp).p x * (otherPair U hd hp x).mass (onSet S b))) ≤
      (iid I (p 1)).p x * (if common R U x (b i) then
        rear p R U.card J.card (b i) ^ (S ∩ J).card * (iid I (p 0)).mass (onSet S b) else 0) := by
  by_cases a : 0 < (firstPair U hd hp).p x
  · have pos := late_pos hs hd hp pl a
    by_cases ok : common R U x (b i)
    · rw [if_pos ok]
      have g := boosted_atoms hd hp U S x b pos (b i) low
      rw [mul_pow,← pow_mul] at g
      have l := loadPair_le hp U (k:=(S ∩ J).card) (card_pos.mpr ⟨i,hi⟩)
        (card_le_card inter_subset_right) x pos
      have q := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l
        (pow_nonneg hp.le (U.card*(S ∩ J).card))) (Law.mass_nonneg _ _)).trans g
      have c := mul_le_mul_of_nonneg_left q ((iid I (p 1)).nn x)
      rw [mul_left_comm,← mul_assoc (normalPair p R U J.card),first_atom hs hd hp pl]
      refine le_trans (le_of_eq ?_) c
      ring
    rw [if_neg ok,must_fit hd hp U S x b pos hi ok]
    simp
  have g := (not_lt.mp a).antisymm ((firstPair U hd hp).nn x)
  rw [g,zero_mul,mul_zero,mul_zero]
  apply mul_nonneg (Law.nn _ _)
  split
  · exact mul_nonneg (pow_nonneg (boosted_price _ hd hp _).1.le _) (Law.mass_nonneg _ _)
  · exact le_rfl

end FormalResearch.Discrete.Paths.Fan
