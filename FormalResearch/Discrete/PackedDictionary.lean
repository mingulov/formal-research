import FormalResearch.Discrete.PackedParity

/-!
# Repeated roots and the number of returns

Once a collision exists, interpolation on the distinct support
forces every multiplicity to be a multiple of three. Encode all
such lists by a dictionary and a map into its slots.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r s t l m q : ℕ} {J : Type}


variable {K ι : Type} [Field K] [CharP K 3] [Fintype ι] (x : ι → K)

theorem triple_count (h : Moments x) (hn : ¬ Function.Injective x) (a : K)
    (ha : a ∈ univ.image x) : 3 ∣ #{i | x i = a} := by
  let S := univ.image x
  have lt : S.card < Fintype.card ι := by
    rw [← card_univ]
    exact lt_of_le_of_ne card_image_le fun e => hn
      (Set.injOn_univ.mp (by simpa using (card_image_iff.mp e)))
  let R := S.erase a
  have sa : 0 < S.card := card_pos.mpr ⟨a,ha⟩
  have z := product_test x h id R 0 (by unfold R; rw [card_erase_of_mem (show a ∈ S from ha)]; omega)
  simp only [pow_zero,one_mul,id_eq] at z
  let P := ∏ y ∈ R, (a-y)
  have nz : P ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ hy => sub_ne_zero.mpr (ne_of_mem_erase hy).symm
  have g : (#{i | x i = a} : K) * P = 0 := by
    rw [← nsmul_eq_mul,← sum_const,sum_filter]
    refine Eq.trans ?_ z
    apply sum_congr rfl
    intro i _
    by_cases b : x i = a
    · simp [b,P]
    rw [if_neg b]
    exact (prod_eq_zero (mem_erase.mpr ⟨b,mem_image_of_mem x (mem_univ i)⟩) (sub_self _)).symm
  exact (CharP.cast_eq_zero_iff K 3 _).mp ((mul_eq_zero.mp g).resolve_right nz)

theorem few_letters (h : Moments x) (hn : ¬ Function.Injective x)
    (hi : Fintype.card ι = 3*l) : (univ.image x).card ≤ l := by
  have sum : (∑ a ∈ univ.image x, #{i | x i = a}) = 3*l := by
    have eq := sum_card_fiberwise_eq_card_filter univ (univ.image x) x
    rw [filter_true_of_mem (fun i hi => mem_image_of_mem x hi),card_univ,hi] at eq
    exact eq
  have low : (univ.image x).card * 3 ≤ 3*l := by
    rw [← sum,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro a ha
    apply Nat.le_of_dvd _ (triple_count x h hn a ha)
    obtain ⟨i,hi,e⟩ := mem_image.mp ha
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,e⟩⟩
  omega

variable [Fintype K]

theorem moment_count [DecidableEq ι] (hi : Fintype.card ι = 3*l)
    (hl : l % 4 = 2) (hk : Fintype.card K % 4 = 3) :
    #{x : ι → K | Moments x} ≤ Fintype.card K ^ l * l^(3*l) := by
  let decode (w : (Fin l → K) × (ι → Fin l)) : ι → K := fun i => w.1 (w.2 i)
  have bound : #{x : ι → K | Moments x} ≤
      (univ : Finset ((Fin l → K) × (ι → Fin l))).card := by
    apply card_le_card_of_surjOn decode
    intro x hx
    have H := (mem_filter.mp hx).2
    have h := few_letters x H (collision x H (by omega) hk) hi
    let S := univ.image x
    obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card S ≤ Fintype.card (Fin l) by rw [Fintype.card_coe,Fintype.card_fin]; exact h)
    let w (i : ι) : S := ⟨x i,mem_image_of_mem x (mem_univ _)⟩
    refine ⟨(Function.extend u Subtype.val (fun _ => 0),fun i => u (w i)),mem_univ _,?_⟩
    exact funext fun i => u.injective.extend_apply Subtype.val (fun _ => 0) (w i)
  simpa only [card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,hi] using bound

end FormalResearch.Discrete.Tight.Packed
