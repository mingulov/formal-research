import FormalResearch.Discrete.PackedArcLine

/-!
# The unrestricted six-point obstruction in multiples of four or six
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Algebra Trice K] [Fintype K]
  {k t : ℕ}

theorem arc_arbitrary (β : K ≃ₗ[Trice] Signal k) (d : 6∣k)
    (f : K → Signal t) (h : SideSafe β 2 f) : 2≤t := by
  let F := GaloisField 3 6
  let : Fintype F := Fintype.ofFinite _
  have q : Fintype.card F=729 := by
    rw [← Nat.card_eq_fintype_card];exact GaloisField.card 3 6 (by decide)
  obtain ⟨e⟩ := arc_embedding β d
  by_contra! b
  have s : ∃ y : SixReturns K, ∀ i, ∑ j, f (y.val j) i=0 := by
    by_cases a : t=0
    · obtain ⟨x,_,_⟩ := arc_line q e 1 0 one_ne_zero (fun _ => 0)
      exact ⟨x,fun i => by have := i.isLt;omega⟩
    let i : Fin t := ⟨0,by omega⟩
    obtain ⟨x,r,_⟩ := arc_line q e 1 0 one_ne_zero (fun x => f x i)
    exact ⟨x,fun j => by rw [show j=i from Fin.ext (by omega)];exact r⟩
  obtain ⟨x,v⟩ := s
  exact side_shield β f h (by decide) x.val x.property.2 x.property.1 (fun _ => rfl) v


theorem arc_either (β : K ≃ₗ[Trice] Signal k) (d : 4∣k ∨ 6∣k)
    (f : K → Signal t) (h : SideSafe β 2 f) : 2≤t := by
  rcases d with d|d
  · exact pivot_arbitrary β d f h
  exact arc_arbitrary β d f h

end FormalResearch.Discrete.Tight.Packed
