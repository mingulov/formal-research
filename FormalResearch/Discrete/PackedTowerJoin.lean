import FormalResearch.Discrete.PackedTowerChart

/-!
# The combined linear and side-check budget
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Algebra Trice K] {a k t : ℕ}

theorem joined_budget (β : K ≃ₗ[Trice] Signal k) (f : K → Signal a) (g : K → Signal t)
    (d : Fin t → ℕ) (p : ∀ i, Grade 1 (fun x => f x i))
    (q : ∀ i, Grade (d i) (fun x => g x i)) (u : ∀ i, f 0 i=0) (v : ∀ i, g 0 i=0)
    (j : ∀ x, x≠0 → (∀ i, f x i=0) → (∀ i, g x i=0) → False) :
    k≤a+∑ i, d i := by
  let w := fun x => Fin.append (f x) (g x)
  let y := Fin.append (fun _ : Fin a => 1) d
  have e : ∀ i, Grade (y i) (fun x => w x i) := by
    intro i
    refine Fin.addCases ?_ ?_ i <;> intro z
    · simpa only [y,w,Fin.append_left] using p z
    simpa only [y,w,Fin.append_right] using q z
  have b : ∀ i, w 0 i=0 := by
    intro i
    refine Fin.addCases ?_ ?_ i <;> intro z <;> simp [w,u,v]
  have c : ∀ x, x≠0 → (∀ i, w x i=0) → False := by
    intro x h t'
    exact j x h (fun i => by simpa [w] using t' (Fin.castAdd t i))
      (fun i => by simpa [w] using t' (Fin.natAdd a i))
  have r := grade_no_kernel β w y e b c
  rw [Fin.sum_univ_add] at r
  simpa only [y,Fin.append_left,Fin.append_right,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one] using r

end FormalResearch.Discrete.Tight.Packed
