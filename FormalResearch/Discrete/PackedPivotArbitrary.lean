import FormalResearch.Discrete.PackedPivotLine

/-!
# Sharp unrestricted side width in dimension four
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Algebra Trice K] [Fintype K]
  {k t : ℕ}

theorem pivot_arbitrary (β : K ≃ₗ[Trice] Signal k) (d : 4∣k)
    (f : K → Signal t) (h : SideSafe β 2 f) : 2≤t := by
  let F := GaloisField 3 4
  let : Fintype F := Fintype.ofFinite _
  have q : Fintype.card F=81 := by
    rw [← Nat.card_eq_fintype_card];exact GaloisField.card 3 4 (by decide)
  obtain ⟨e⟩ := pivot_embedding β d
  by_contra! b
  have s : ∃ y : SixReturns K, ∀ i, ∑ j, f (y.val j) i=0 := by
    by_cases a : t=0
    · obtain ⟨x,_,_⟩ := pivot_line q e 1 0 one_ne_zero (fun _ => 0)
      exact ⟨x,fun i => by have := i.isLt;omega⟩
    let i : Fin t := ⟨0,by omega⟩
    obtain ⟨x,r,_⟩ := pivot_line q e 1 0 one_ne_zero (fun x => f x i)
    exact ⟨x,fun j => by rw [show j=i from Fin.ext (by omega)];exact r⟩
  obtain ⟨x,v⟩ := s
  exact side_shield β f h (by decide) x.val x.property.2 x.property.1 (fun _ => rfl) v

variable [CharP K 3]

/-- No degree assumption on the lower bound. -/
theorem pivot_four (β : K ≃ₗ[Trice] Signal 4) :
    (∃ f : K → Signal 2, SideSafe β 2 f ∧ ∀ i, Grade 2 (fun x => f x i)) ∧
    ∀ t, ∀ f : K → Signal t, SideSafe β 2 f → 2≤t := by
  obtain ⟨⟨σ,p,g⟩,_,_⟩ := six_quadratic_width (s:=2) β (by decide)
  exact ⟨⟨_,p,g⟩,fun _ f => pivot_arbitrary β (dvd_refl _) f⟩

end FormalResearch.Discrete.Tight.Packed
