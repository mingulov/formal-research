import FormalResearch.Discrete.PackedStripHoles

/-!
# Why the two missing points obstruct additive closure
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} {s : ℕ}

theorem strip_not_additive (p : 2≤s) (g : K → Signal (s+1))
    (d : ∀ b : Trice, ∀ y : Signal s, ((∃ z, g z=Fin.cons b y) ↔ (y=0 → b=0))) :
    ¬∃ U : AddSubgroup (Signal (s+1)), (U : Set (Signal (s+1)))=Set.range g := by
  rintro ⟨U,e⟩
  let y : Signal s := fun _ => 1
  have a : y≠0 := fun c => one_ne_zero (congrFun c ⟨0,by omega⟩)
  have t (b : Trice) : Fin.cons b y ∈ U := by
    change (Fin.cons b y : Signal (s+1)) ∈ (U : Set (Signal (s+1)))
    rw [e]
    exact (d b y).mpr (fun w => (a w).elim)
  have r := U.sub_mem (t 1) (t 0)
  have u : (Fin.cons (1:Trice) y - Fin.cons 0 y : Signal (s+1))=Fin.cons 1 (0 : Signal s) := by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    intro j
    simp
  rw [u] at r
  apply one_ne_zero ((d 1 0).mp _ rfl)
  change Fin.cons (1:Trice) (0 : Signal s) ∈ Set.range g
  rw [← e]
  exact r

end FormalResearch.Discrete.Tight.Packed
