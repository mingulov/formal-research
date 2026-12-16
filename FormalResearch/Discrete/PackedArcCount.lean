import FormalResearch.Discrete.PackedArcEncode

/-!
# A quantitative obstruction from the order-729 subfield
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Algebra Trice K] [Fintype K] {k : ℕ}

theorem arc_count (β : K ≃ₗ[Trice] Signal k) (d : 6∣k) (f : K → Trice) :
    10*(3^k*(3^k-1)) ≤ 7371 * #{x : Fin 6 → K | Moments x ∧ Function.Injective x ∧ ∑ i, f (x i)=0} := by
  let F := GaloisField 3 6
  let : Fintype F := Fintype.ofFinite _
  have q : Fintype.card F=729 := by
    rw [← Nat.card_eq_fintype_card];exact GaloisField.card 3 6 (by decide)
  obtain ⟨e⟩ := arc_embedding β d
  obtain ⟨C,h⟩ := arc_encode q e f
  have r := Fintype.card_le_of_injective C h
  rw [Fintype.card_prod,pivot_line_count,Fintype.card_prod,pivot_line_count,
    Fintype.card_perm,Fintype.card_fin,q,orbit_field_size β] at r
  unfold PivotBad at r
  rw [Fintype.card_subtype,show Nat.factorial 6=720 by decide] at r
  omega

end FormalResearch.Discrete.Tight.Packed
