import FormalResearch.Discrete.PackedBeamEncoding

/-!
# Improved unrestricted miss counts
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F]
  [Algebra Trice F] [Algebra Trice K] {n k : ℕ}

theorem beam_total (e : F →ₐ[Trice] K) (f : K → Trice)
    (p : ∀ g : F → Trice, BeamMany n g) :
    (Fintype.card K*(Fintype.card K-1))*21600 ≤
      Fintype.card (PivotBad f)*(Fintype.card F*(Fintype.card F-1)*n) := by
  obtain ⟨C,h⟩ := beam_encode e f p
  have r := Fintype.card_le_of_injective C h
  unfold BeamIndex at r
  rw [Fintype.card_prod,pivot_line_count,Fintype.card_prod,Fintype.card_perm,
    Fintype.card_fin,Fintype.card_fin,Fintype.card_prod,Fintype.card_prod,
    pivot_line_count,Fintype.card_fin,show Nat.factorial 6=720 by decide] at r
  exact r

omit [Field F] [Fintype F] [Algebra Trice F] in
theorem beam_four (β : K ≃ₗ[Trice] Signal k) (d : 4∣k) (f : K → Trice) :
    2*(3^k*(3^k-1)) ≤ 3 * #{x : Fin 6 → K | Moments x ∧ Function.Injective x ∧
      ∑ i, f (x i)=0} := by
  let F := GaloisField 3 4
  let : Fintype F := Fintype.ofFinite _
  have q : Fintype.card F=81 := by
    rw [← Nat.card_eq_fintype_card];exact GaloisField.card 3 4 (by decide)
  obtain ⟨e⟩ := pivot_embedding β d
  have t := beam_total e f (beam_pivot q)
  unfold PivotBad at t
  rw [Fintype.card_subtype,q,orbit_field_size β] at t
  omega

omit [Field F] [Fintype F] [Algebra Trice F] in
theorem beam_six (β : K ≃ₗ[Trice] Signal k) (d : 6∣k) (f : K → Trice) :
    100*(3^k*(3^k-1)) ≤ 2457 * #{x : Fin 6 → K | Moments x ∧ Function.Injective x ∧
      ∑ i, f (x i)=0} := by
  let F := GaloisField 3 6
  let : Fintype F := Fintype.ofFinite _
  have q : Fintype.card F=729 := by
    rw [← Nat.card_eq_fintype_card];exact GaloisField.card 3 6 (by decide)
  obtain ⟨e⟩ := arc_embedding β d
  have t := beam_total e f (beam_arc q)
  unfold PivotBad at t
  rw [Fintype.card_subtype,q,orbit_field_size β] at t
  omega

end FormalResearch.Discrete.Tight.Packed
