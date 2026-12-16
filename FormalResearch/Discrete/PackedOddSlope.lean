import FormalResearch.Discrete.PackedShort

/-!
# The missing power detects the common slope

For odd list length, the signed product forces the missing moment
to be a square whenever minus one is a square. This uses neither
the characteristic nor a separability hypothesis.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K ι : Type} [Field K] [Fintype ι] (x : ι → K)

/-- Keep the leading term rather than discarding the whole polynomial. -/
theorem odd_leading (h : Moments x) {α : Type} (w : α → K) (S : Finset α)
    (j : ℕ) (hj : j+S.card+1 ≤ Fintype.card ι) :
    ∑ i, x i^j * ∏ a ∈ S, (x i - w a) = ∑ i, x i^(j+S.card) := by
  induction S using Finset.induction_on generalizing j with
  | empty => simp
  | @insert a S ha ih =>
    rw [card_insert_of_notMem ha] at hj ⊢
    have A := ih (j+1) (by omega)
    have B := product_test x h w S j (by omega)
    rw [show j+(S.card+1) = j+1+S.card by omega,← A]
    have z := congrArg (w a * ·) B
    rw [mul_sum,mul_zero] at z
    rw [← sub_zero (∑ i, x i^(j+1) * ∏ b ∈ S, (x i - w b)),← z,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [prod_insert ha]
    ring

theorem odd_slope (h : Moments x) (i : ι) :
    slopeAt x i = ∑ a, x a^(Fintype.card ι-1) := by
  have n := Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨i⟩)
  have t := odd_leading x h x (univ.erase i) 0
    (by rw [card_erase_of_mem (mem_univ _),card_univ]; omega)
  simp only [pow_zero,one_mul,zero_add,card_erase_of_mem (mem_univ _),card_univ,slope_sum] at t
  exact t

theorem odd_square (h : Moments x) (o : Odd (Fintype.card ι)) (u : IsSquare (-1:K)) :
    IsSquare (∑ a, x a^(Fintype.card ι-1)) := by
  let c := ∑ a, x a^(Fintype.card ι-1)
  change IsSquare c
  by_cases z : c = 0
  · exact z.symm ▸ (show IsSquare (0:K) by exact ⟨0,by simp⟩)
  obtain ⟨b,hb⟩ := signed_pairs x univ
  change (∏ i, slopeAt x i) = _ at hb
  simp only [odd_slope x h,prod_const,card_univ] at hb
  have s : IsSquare (c ^ Fintype.card ι) := hb.symm ▸
    (u.pow ((Fintype.card ι).choose 2) |>.mul (IsSquare.sq b))
  obtain ⟨d,e⟩ := o
  rw [e,pow_succ,pow_mul] at s
  have g := s.div ((IsSquare.sq c).pow d)
  rwa [mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero d (pow_ne_zero 2 z))] at g

theorem odd_collision (h : Moments x) (o : Odd (Fintype.card ι)) (u : IsSquare (-1:K))
    (w : IsSquare (∑ a, x a^(Fintype.card ι-1)) → ∑ a, x a^(Fintype.card ι-1) = 0) :
    ¬Function.Injective x := by
  have z := w (odd_square x h o u)
  intro inj
  have : Nonempty ι := Fintype.card_pos_iff.mp (by obtain ⟨d,e⟩ := o; omega)
  let a := Classical.arbitrary ι
  have p : slopeAt x a ≠ 0 :=
    prod_ne_zero_iff.mpr (fun j hj => sub_ne_zero.mpr (fun e => ne_of_mem_erase hj (inj e.symm)))
  exact p ((odd_slope x h a).trans z)

end FormalResearch.Discrete.Tight.Packed
