import FormalResearch.Discrete.PackedMoments

/-!
# The parity obstruction for distinct entries

Each unordered pair contributes a minus sign and a square. The
moment tests force all omitted-index products to coincide. For
2 mod 4 terms this would make −1 a square in the field.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r s t l m q : ℕ} {J : Type}


variable {K ι : Type} [Field K] (x : ι → K)

theorem signed_pairs (S : Finset ι) :
    ∃ b : K, (∏ i ∈ S, ∏ j ∈ S.erase i, (x i - x j)) =
      (-1)^(S.card.choose 2) * b^2 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨b,hb⟩ := ih
    let P := ∏ i ∈ S, (x a - x i)
    refine ⟨P*b,?_⟩
    rw [prod_insert ha,erase_insert ha,card_insert_of_notMem ha,
      Nat.choose_succ_succ',Nat.choose_one_right,pow_add]
    have eq (i : ι) (hi : i ∈ S) :
        (∏ j ∈ (insert a S).erase i, (x i - x j)) =
          ((-1)*(x a - x i)) * ∏ j ∈ S.erase i, (x i - x j) := by
      have ne : a ≠ i := fun e => ha (e.symm ▸ hi)
      rw [erase_insert_of_ne ne,prod_insert (fun h => ha (mem_of_mem_erase h))]
      ring
    rw [prod_congr rfl eq,prod_mul_distrib,prod_mul_distrib,prod_const,hb]
    unfold P
    ring

theorem odd_pairs {n : ℕ} (h : n % 4 = 2) : Odd (n.choose 2) := by
  have a : Odd (n/2) := Nat.odd_iff.mpr (by omega)
  have b : Odd (n-1) := Nat.odd_iff.mpr (by omega)
  rw [Nat.choose_two_right,show n*(n-1) = 2*(n/2*(n-1)) from by
    rw [← mul_assoc,show 2*(n/2) = n by omega],Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact a.mul b

theorem no_minus_one [Fintype K] [CharP K 3]
    (h : Fintype.card K % 4 = 3) (z : K) : z^2 ≠ -1 := by
  intro hz
  have nz : z ≠ 0 := by intro e; rw [e] at hz; simp at hz
  have a := FiniteField.pow_card_sub_one_eq_one z nz
  have b : Odd ((Fintype.card K - 1)/2) := Nat.odd_iff.mpr (by omega)
  rw [show Fintype.card K - 1 = 2*((Fintype.card K - 1)/2) by omega,
    pow_mul,hz,b.neg_one_pow] at a
  have c : (2:K) = 0 := by rw [← one_add_one_eq_two]; exact neg_eq_iff_add_eq_zero.mp a
  have p := (CharP.cast_eq_zero_iff K 3 2).mp (by simpa using c)
  omega

theorem collision [Fintype ι] [Fintype K] [CharP K 3] (h : Moments x)
    (hi : Fintype.card ι % 4 = 2) (hk : Fintype.card K % 4 = 3) :
    ¬ Function.Injective x := by
  intro inj
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let a := Classical.arbitrary ι
  have p : slopeAt x a ≠ 0 :=
    prod_ne_zero_iff.mpr (fun j hj => sub_ne_zero.mpr (fun e => ne_of_mem_erase hj (inj e.symm)))
  obtain ⟨b,hb⟩ := signed_pairs x univ
  change (∏ i, slopeAt x i) = _ at hb
  have same (i : ι) := slope_equal x h i a
  simp only [same,prod_const,card_univ,(odd_pairs hi).neg_one_pow] at hb
  let c := slopeAt x a ^ (Fintype.card ι / 2)
  have eq : c ^ 2 = -(b^2) := by
    unfold c
    rw [← pow_mul,show Fintype.card ι / 2 * 2 = Fintype.card ι by omega,hb,neg_one_mul]
  have pc : c ≠ 0 := pow_ne_zero _ p
  apply no_minus_one hk (b/c)
  rw [div_pow,div_eq_iff (pow_ne_zero _ pc),eq]
  ring

end FormalResearch.Discrete.Tight.Packed
