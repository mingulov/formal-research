import FormalResearch.Discrete.PackedTowerPower

/-!
# Exact degree via the single and doubled moments
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K]
  {k l t a r j s : ℕ} (β : K ≃ₗ[Trice] Signal k)

/-- A certified degree bound and width attaining it; no narrower-degree
repair can work at any width. -/
def DegreeSharp (β : K ≃ₗ[Trice] Signal k) (l d t : ℕ) :=
  (∃ f : K → Signal t, SideSafe β l f ∧ ∀ i, Grade d (fun x => f x i)) ∧
    ∀ u, ∀ g : K → Signal u, (∀ i, Grade (d-1) (fun x => g x i)) → ¬ SideSafe β l g

theorem tower_grade_read (σ : K →ₗ[Trice] Signal t) (h : 1≤l)
    (q : 2*(3*l-1)=3^j+1) (a : ℕ) (i : Fin t) :
    Grade (2*a+2) (fun x => σ (x^(2*(3*(3^a*l)-1))) i) :=
  grade_push (tower_twice_grade j h q a) (fun y => σ y i) (by intro x y;rw [map_sub];rfl)

variable [Fintype K]

theorem tower_sharp (h : 1≤l) (q : 2*(3*l-1)=3^j+1)
    (v : 3*l-1 ∣ 3^r-1) (c : 1≤r) (e : r∣k) (y : a*r<k) :
    DegreeSharp β (3^a*l) (2*a+2) k := by
  refine ⟨⟨fun x => β (x^(2*(3*(3^a*l)-1))),?_,tower_grade_read β.toLinearMap h q a⟩,?_⟩
  · intro x w i
    have d : 1≤3^a*l := by exact Nat.mul_pos (by positivity) h
    have u := twice_return β β.toLinearMap (Fintype.card_fin _) d
      (fun z g _ => (map_eq_zero_iff β β.injective).mp g) x w
    rw [card_image_of_injective _ i,card_univ,Fintype.card_fin] at u
    omega
  intro t f p
  rw [show 2*a+2-1=2*a+1 by omega] at p
  exact tower_impossible β (by omega) v c e y f p

theorem tower_half_sharp (γ : K ≃ₗ[Trice] Signal (2*s)) (h : 1≤l) (q : 2*(3*l-1)=3^j+1)
    (v : 3*l-1 ∣ 3^r-1) (c : 1≤r) (e : r∣2*s) (y : a*r<2*s) :
    DegreeSharp γ (3^a*l) (2*a+2) s := by
  obtain ⟨σ,w⟩ := twice_common γ (by omega)
  have d : 1≤3^a*l := by exact Nat.mul_pos (by positivity) h
  exact ⟨⟨_,w _ d,tower_grade_read σ h q a⟩,(tower_sharp γ h q v c e y).2⟩

end FormalResearch.Discrete.Tight.Packed
