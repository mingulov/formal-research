import FormalResearch.Discrete.PackedPivotEncode

/-!
# A quantitative obstruction for every scalar function
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Algebra Trice K] [Fintype K] {k : ℕ}

omit [Algebra Trice K] in
theorem pivot_line_count (K : Type) [Field K] [Fintype K] :
    Fintype.card (PivotLines K) = Fintype.card K*(Fintype.card K-1) := by
  unfold PivotLines
  rw [Fintype.card_prod,Fintype.card_subtype_compl (fun a : K => a=0),
    Fintype.card_subtype_eq,mul_comm]

theorem pivot_count (β : K ≃ₗ[Trice] Signal k) (d : 4∣k) (f : K → Trice) :
    3^k*(3^k-1) ≤ 9 * #{x : Fin 6 → K | Moments x ∧ Function.Injective x ∧ ∑ i, f (x i)=0} := by
  let F := GaloisField 3 4
  let : Fintype F := Fintype.ofFinite _
  have q : Fintype.card F=81 := by
    rw [← Nat.card_eq_fintype_card];exact GaloisField.card 3 4 (by decide)
  obtain ⟨e⟩ := pivot_embedding β d
  obtain ⟨C,h⟩ := pivot_encode q e f
  have r := Fintype.card_le_of_injective C h
  rw [Fintype.card_prod,pivot_line_count,Fintype.card_prod,pivot_line_count,
    Fintype.card_perm,Fintype.card_fin,q,orbit_field_size β] at r
  unfold PivotBad at r
  rw [Fintype.card_subtype,show Nat.factorial 6=720 by decide] at r
  omega

end FormalResearch.Discrete.Tight.Packed
