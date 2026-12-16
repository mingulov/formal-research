import FormalResearch.Discrete.PackedStripOnto

/-!
# Every width is attained, and equality means surjectivity
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K] [CharP K 3] [Algebra Trice K]
  {s t l : ℕ} (β : K ≃ₗ[Trice] Signal (2*s))

theorem strip_projection (d : t≤s) :
    ∃ C : Signal s →+ Signal t, Function.Surjective C ∧
      ∀ y i, C y i=y (Fin.castLE d i) := by
  let C : Signal s →+ Signal t :=
    ⟨⟨fun x i => x (Fin.castLE d i),rfl⟩,fun _ _ => rfl⟩
  refine ⟨C,?_,fun _ _ => rfl⟩
  intro y
  let x (i : Fin s) := if h : i.val<t then y ⟨i.val,h⟩ else 0
  refine ⟨x,?_⟩
  funext i
  change x (Fin.castLE d i)=y i
  simp [x]

include β in
theorem strip_truncate (h : 2*(3*l-1)=3^s+1) (p : 2≤s) (d : t≤s) :
    ∃ f : K → Signal t, (∀ i, Grade 2 (fun z => f z i)) ∧
      ∃ B : normFixed K s →+ Signal t, FactorsOn β l f B ∧ Function.Surjective B := by
  obtain ⟨f,g,u⟩ := strip_safe β h p
  obtain ⟨A,r⟩ := norm_canonical β h p f g u
  obtain ⟨C,w,m⟩ := strip_projection d
  refine ⟨C ∘ f,?_,C.comp A.toAddMonoidHom,?_,w.comp A.surjective⟩
  · intro i
    simp only [Function.comp_apply,m]
    exact g _
  intro x e
  change (∑ j, C (f (x j)))=C (A.toAddMonoidHom _)
  rw [← map_sum,r x e]

theorem strip_attain_iff (h : 2*(3*l-1)=3^s+1) (p : 2≤s) {f : K → Signal t}
    {B : normFixed K s →+ Signal t} (e : FactorsOn β l f B) (x : StripReturns K l) :
    3^t*(stripMass (stripSamples x.val f) 0+3^s)=(3^s+1)*3^s ↔ Function.Surjective B := by
  have y := strip_realized β h p e x 0
  rw [stripWeight,if_pos rfl,mul_one] at y
  rw [y,mul_left_comm (3^t)]
  have w := strip_onto B
  rw [strip_card,strip_fixed β h p] at w
  rw [← w]
  exact ⟨fun u => Nat.eq_of_mul_eq_mul_left (by positivity) u,fun t => by rw [t]⟩

end FormalResearch.Discrete.Tight.Packed
