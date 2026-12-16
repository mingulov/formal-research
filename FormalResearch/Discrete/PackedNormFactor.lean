import FormalResearch.Discrete.PackedNormRealize

/-!
# A unique additive representation on all prefix returns
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K] [Fintype K] {s l t : ℕ}
  (β : K ≃ₗ[Trice] Signal (2*s))

def normSymbol (β : K ≃ₗ[Trice] Signal (2*s)) (x : K) : normFixed K s :=
  normAtom (orbit_field_size β) x

def FactorsOn (l : ℕ) (f : K → Signal t) (B : normFixed K s →+ Signal t) :=
  ∀ x : Fin (3*l) → K, Moments x → ∑ i, f (x i) = B (∑ i, normSymbol β (x i))

theorem norm_factor (h : 2*(3*l-1)=3^s+1) (e : 2 ≤ s)
    (f : K → Signal t) (p : ∀ i, Grade 2 (fun x => f x i)) :
    ∃ B : normFixed K s →+ Signal t, FactorsOn β l f B := by
  obtain ⟨A,v⟩ := norm_signals β h e f p
  let c := orbit_field_size β
  have m : ∀ a : normFixed K s, ∃ y : Signal t, primeRead t y=A (a:K) := by
    intro a
    by_cases r : a=0
    · refine ⟨0,?_⟩
      rw [r,map_zero,AddSubgroup.coe_zero,map_zero]
    obtain ⟨x,_,w,z⟩ := norm_realize c h a r
    refine ⟨∑ i, f (x i),?_⟩
    rw [v x w,← norm_total c,z]
  choose B u using m
  have g : B 0=0 := by
    apply primeRead_injective (K:=K)
    rw [u,AddSubgroup.coe_zero,map_zero,map_zero]
  have j : ∀ a b, B (a+b)=B a+B b := by
    intro a b
    apply primeRead_injective (K:=K)
    rw [u,map_add,u,u,AddSubgroup.coe_add,map_add]
  refine ⟨⟨⟨B,g⟩,j⟩,?_⟩
  intro x w
  apply primeRead_injective (K:=K)
  change primeRead t (∑ i, f (x i)) = primeRead (K:=K) t (B _)
  rw [u,v x w]
  exact congrArg A (norm_total c x).symm

theorem norm_factor_unique (h : 2*(3*l-1)=3^s+1)
    {f : K → Signal t} {B D : normFixed K s →+ Signal t}
    (p : FactorsOn β l f B) (r : FactorsOn β l f D) : B=D := by
  ext a : 1
  by_cases z : a=0
  · rw [z,map_zero,map_zero]
  obtain ⟨x,_,w,y⟩ := norm_realize (orbit_field_size β) h a z
  rw [← y]
  exact (p x w).symm.trans (r x w)

end FormalResearch.Discrete.Tight.Packed
