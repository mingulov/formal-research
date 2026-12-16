import FormalResearch.Discrete.PackedTowerCost

/-!
# Degree obstructions and output budgets at multiplied lengths
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K] [Fintype K]
  {k a r b t l : ℕ} (β : K ≃ₗ[Trice] Signal k)

theorem tower_impossible (e : 3*l=b+1) (v : b ∣ 3^r-1) (c : 1≤r) (j : r∣k)
    (q : a*r<k) (f : K → Signal t)
    (p : ∀ i, Grade (2*a+1) (fun x => f x i)) : ¬SideSafe β (3^a*l) f := by
  intro h
  have u := tower_const β e v c j f h p
  rw [towerCost_small b (by omega : 2*a+1-2*a≤1),mul_zero,add_zero] at u
  omega

theorem tower_obstruction (e : 3*l=b+1) (v : b ∣ 3^r-1) (c : 1≤r) (j : r∣k)
    (d : ∀ i : ℕ, ¬b∣3^i+1) (q : a*r<k) (f : K → Signal t)
    (p : ∀ i, Grade (2*a+2) (fun x => f x i)) : ¬SideSafe β (3^a*l) f := by
  intro h
  have u := tower_const β e v c j f h p
  have z : towerCost b (2*a+2-2*a)=0 := by
    apply if_pos
    refine Or.inr ⟨?_,d⟩
    unfold roundPacket
    split <;> omega
  rw [z,mul_zero,add_zero] at u
  omega

theorem tower_width (e : 3*l=b+1) (v : b ∣ 3^r-1) (c : 1≤r) (j : r∣k)
    (f : K → Signal t) (h : SideSafe β (3^a*l) f)
    (p : ∀ i, Grade (2*a+2) (fun x => f x i) ∨ (Even b ∧ Grade (2*a+3) (fun x => f x i))) :
    k≤a*r+2*t := by
  let d := fun _ : Fin t => if Even b then 2*a+3 else 2*a+2
  have w : ∀ i, Grade (d i) (fun x => f x i) := by
    intro i
    unfold d
    rcases p i with y|⟨z,y⟩
    · exact grade_mono y (by split <;> omega)
    rwa [if_pos z]
  have u := tower_bound β e v c j f d h w
  have T : (∑ i, towerCost b (d i-2*a)) ≤ ∑ _ : Fin t, (2:ℕ) := by
    apply sum_le_sum
    intro i _
    unfold d
    split
    · next z => exact towerCost_even z (by omega)
    exact (towerCost_le _ _).trans (by omega)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm t 2] at T
  omega

end FormalResearch.Discrete.Tight.Packed
