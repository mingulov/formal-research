import FormalResearch.Discrete.PackedStripSupport

/-!
# A full-span packet with exactly two holes
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {s : ℕ}

theorem strip_two {V : Type} [Fintype V] (p : 2≤s) (g : V → Signal (s+1))
    (d : ∀ b : Trice, ∀ y : Signal s, ((∃ z, g z=Fin.cons b y) ↔ (y=0 → b=0))) :
    StripIndependent g ∧ #{b | ¬∃ z, g z=b}=2 := by
  have e (x : Signal (s+1)) : ∃ b : Trice, ∃ y : Signal s, x=Fin.cons b y :=
    ⟨x 0,Fin.tail x,(Fin.cons_self_tail x).symm⟩
  constructor
  · intro c v
    have t (b : Trice) (y : Signal s) (a : y≠0) :
        stripRead c (Fin.cons b y)=0 := by
      obtain ⟨z,w⟩ := (d b y).mpr (fun t => (a t).elim)
      rw [← w,v]
    have u (x : Signal (s+1)) : stripRead c x=0 := by
      obtain ⟨b,y,rfl⟩ := e x
      by_cases a : y=0
      · let r : Signal s := fun _ => 1
        have z : r≠0 := fun q => one_ne_zero (congrFun q ⟨0,by omega⟩)
        have w : (Fin.cons b y : Signal (s+1))=Fin.cons b r-Fin.cons 0 r := by
          funext i
          refine Fin.cases ?_ ?_ i
          · simp
          intro j
          simp [a]
        rw [w,map_sub,t b r z,t 0 r z,sub_self]
      exact t _ _ a
    funext j
    have w := u (Pi.single j 1)
    change ∑ i, c i*((Pi.single j 1 : Signal (s+1)) i)=0 at w
    simpa [Pi.single_apply] using w
  rw [card_eq_two]
  refine ⟨Fin.cons 1 0,Fin.cons (-1) 0,?_,?_⟩
  · simp only [Ne,Fin.cons_inj];decide
  ext x
  obtain ⟨b,y,rfl⟩ := e x
  simp only [mem_filter,mem_univ,true_and,d,mem_insert,mem_singleton,Fin.cons_inj]
  by_cases a : y=0
  · simp only [a,forall_const,and_true]
    exact (show ∀ b : Trice, ¬b=0 ↔ b=1 ∨ b= -1 by decide) b
  simp [a]

variable {K : Type} [Field K] [CharP K 3] [Fintype K] [Algebra Trice K]
  {l k : ℕ} (β : K ≃ₗ[Trice] Signal k)

include β in
theorem strip_cliff (h : 2*(3*l-1)=3^s+1) (p : 2≤s) (d : 2*s∣k) (a : 2*s<k) :
    (∃ x : StripReturns K l, ∃ g : K → Signal (s+1),
      (∀ i, Grade 2 (fun z => g z i)) ∧ StripIndependent (stripSamples x.val g) ∧
      #{b | ¬∃ z, stripSamples x.val g z=b}=2) ∧
    ∀ x : StripReturns K l, ∀ g : K → Signal (s+1),
      (∀ i, Grade 2 (fun z => g z i)) → StripIndependent (stripSamples x.val g) →
      #{b | ¬∃ z, stripSamples x.val g z=b}≤8 := by
  constructor
  · obtain ⟨x,g,u,w⟩ := strip_edge β h p d a
    exact ⟨x,g,u,strip_two p _ w⟩
  intro x g v w
  have u : StripGap x.val s := strip_gap x.property.1 (by
    intro j y
    rw [Fintype.card_fin]
    exact (show ∀ a b : ℕ, a<b-1 → a+2≤b by omega) _ _ (norm_small h p y))
  exact strip_eight β (Fintype.card_fin _) x.property.1 u v w

end FormalResearch.Discrete.Tight.Packed
