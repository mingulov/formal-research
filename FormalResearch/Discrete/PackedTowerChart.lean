import FormalResearch.Discrete.PackedTowerIterate

/-!
# Encoding all scale constraints with one basis
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra Trice F] [Algebra Trice K]
  {a r : ℕ}

def chart (γ : F ≃ₗ[Trice] Signal r) (E : F →ₐ[Trice] K)
    (P : K →+ Signal a) (z : K) : Signal (a*r) := fun i =>
  let j := grid a r i
  P (z*E (γ.symm (Pi.single j.1 1))) j.2

theorem chart_grade (γ : F ≃ₗ[Trice] Signal r) (E : F →ₐ[Trice] K)
    (P : K →+ Signal a) (i : Fin (a*r)) :
    Grade 1 (fun z => chart γ E P z i) := by
  apply grade_linear
  intro x y
  simp only [chart,add_mul,map_add,Pi.add_apply]

theorem chart_zero (γ : F ≃ₗ[Trice] Signal r) (E : F →ₐ[Trice] K)
    (P : K →+ Signal a) (z : K) (q : ∀ i, chart γ E P z i=0) (x : F) :
    P (z*E x)=0 := by
  have u : ∀ i, P (z*E (γ.symm (Pi.single i 1)))=0 := by
    intro i
    funext j
    simpa only [chart,Equiv.apply_symm_apply,Pi.zero_apply]
      using q ((grid a r).symm (i,j))
  have w : ∑ i, Pi.single i (γ x i) = γ x := by
    funext i;rw [Finset.sum_apply];exact Fintype.sum_pi_single i (γ x)
  rw [← γ.symm_apply_apply x,← w,map_sum,map_sum,mul_sum,map_sum]
  apply sum_eq_zero
  intro i _
  rcases (show ∀ t : Trice, t=0 ∨ t=1 ∨ t= -1 by decide) (γ x i) with b|b|b
  · simp [b]
  · rw [b,u]
  rw [b,show (Pi.single i (-1) : Signal r) = -Pi.single i 1 by
      funext j; by_cases v : j=i <;> simp [v],map_neg,map_neg,mul_neg,map_neg,u,neg_zero]

theorem chart_kernel (γ : F ≃ₗ[Trice] Signal r) (E : F →ₐ[Trice] K)
    (P : K →+ Signal a) (z : K) (q : ∀ i, chart γ E P z i=0)
    (b : ℕ) (v : Fˣ) (i : Fin (b+1)) :
    P (orbitList (Units.map E.toMonoidHom v) z b i)=0 := by
  refine Fin.cases ?_ ?_ i
  · simp [orbitList]
  intro j
  simpa [orbitList] using chart_zero γ E P z q ((v:F)^j.val)

end FormalResearch.Discrete.Tight.Packed
