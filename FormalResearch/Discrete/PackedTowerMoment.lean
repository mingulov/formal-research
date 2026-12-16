import FormalResearch.Discrete.PackedTowerFiber

/-!
# The fibre recursion preserves every prefix test
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K ι : Type} [Field K] [CharP K 3] [Algebra Trice K] [Fintype ι]

theorem fiber_moments (x y : ι → K) (h : Moments x) (q : ∀ i, (y i)^3-y i=x i)
    (j b : ℕ) (e : j+3*b+2≤3*Fintype.card ι) :
    ∑ i, (x i)^b*fiberPower (y i) j=0 := by
  induction j using Nat.strong_induction_on generalizing b with
  | h j ih =>
    by_cases p : j=0
    · simp [p,fun z : K => (fiber_small z).1]
    by_cases r : j=1
    · simp [r,fun z : K => (fiber_small z).2.1]
    by_cases s : j=2
    · simp [s,fun z : K => (fiber_small z).2.2,h b (by omega)]
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le' (show 3≤j by omega)
    have u := ih (a+1) (by omega) b (by omega)
    have v := ih a (by omega) (b+1) (by omega)
    simp only [fiber_rec,q,mul_add,sum_add_distrib,u,zero_add]
    simp only [pow_succ,mul_assoc] at v
    exact v

theorem branch_moments (x y : ι → K) (h : Moments x) (q : ∀ i, (y i)^3-y i=x i) (c : K) :
    Moments (fun a : ι × Fin 3 => c*branch (y a.1) a.2) := by
  intro j e
  rw [Fintype.card_prod,Fintype.card_fin] at e
  simp only [mul_pow,← mul_sum]
  rw [Fintype.sum_prod_type]
  have r := fiber_moments x y h q j 0 (by omega)
  simp only [pow_zero,one_mul,fiberPower] at r
  rw [r,mul_zero]

end FormalResearch.Discrete.Tight.Packed
