import FormalResearch.Discrete.PackedBeamCount

/-!
# No small-order exception to the distance
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K] [CharP K 3] {x : Fin 6 → K}

theorem beam_field (p : Moments x) (i : Function.Injective x) :
    81≤Fintype.card K := by
  obtain ⟨n,_,q⟩ := FiniteField.card K 3
  by_cases a : 4≤(n:ℕ)
  · rw [q];exact Nat.pow_le_pow_right (by decide : 0<3) a
  have e : (n:ℕ)=2 := by
    have w : 0<(n:ℕ) := n.property
    have y : Fintype.card K % 4 ≠ 3 := fun t => collision x p (by decide) t i
    have b : (n:ℕ)=1 ∨ (n:ℕ)=2 ∨ (n:ℕ)=3 := by omega
    rcases b with b|b|b
    · exact False.elim (y (by rw [q,b];decide))
    · exact b
    exact False.elim (y (by rw [q,b];decide))
  have w : 0<Fintype.card (SixReturns K) := Fintype.card_pos_iff.mpr ⟨⟨x,p,i⟩⟩
  rw [six_count (by rw [q,e];decide),q,e] at w
  exact False.elim ((by decide : ¬0<2*3^2*(3^2-1)*(3^2-9)) w)

/-- No order restriction: the small fields have no seed. -/
theorem beam_minimum (p : Moments x) (i : Function.Injective x) :
    IsLeast {n | ∃ (c : K) (G : K → K → K), 0<n ∧ beamWeight (beamPacket x c G)=n} 30 :=
  beam_exact ((by decide : 30≤81).trans (beam_field p i)) p i

variable [Algebra Trice K]

theorem beam_gap (f : K → Trice) :
    Fintype.card (PivotBad f)=0 ∨ 4320≤Fintype.card (PivotBad f) := by
  rcases Nat.eq_zero_or_pos (Fintype.card (PivotBad f)) with h|h
  · exact Or.inl h
  obtain ⟨⟨y,p,i,m⟩⟩ := Fintype.card_pos_iff.mp h
  right
  unfold PivotBad
  rw [Fintype.card_subtype]
  exact beam_local ((by decide : 30≤81).trans (beam_field p i)) p i f m

end FormalResearch.Discrete.Tight.Packed
