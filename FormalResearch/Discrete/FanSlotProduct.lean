import FormalResearch.Discrete.FanStarPlan

/-!
# One redraw is controlled by one-coordinate budgets

The product with no changed coordinate plus every term with
one changed coordinate is bounded by the full product expansion.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


variable {W A B q c u : ℝ}


omit [Fintype I] in
theorem one_change (S : Finset I) (x y : I → ℝ)
    (n : ∀ i, 0 ≤ x i) (h : ∀ i, x i ≤ y i) :
    S.prod x + ∑ i ∈ S, (y i-x i)*(S.erase i).prod x ≤ S.prod y := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S g ih =>
    rw [prod_insert g,prod_insert g,sum_insert g,erase_insert g]
    have t : (∑ i ∈ S, (y i-x i)*((insert j S).erase i).prod x) =
        x j * (∑ i ∈ S, (y i-x i)*(S.erase i).prod x) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have e : j ≠ i := fun b => g (b.symm ▸ hi)
      rw [erase_insert_of_ne e,prod_insert (fun h => g (mem_erase.mp h).2)]
      ring
    rw [t]
    have r := prod_le_prod (s:=S) (fun i _ => n i) (fun i _ => h i)
    linarith only [mul_le_mul_of_nonneg_left ih (n j),
      mul_le_mul_of_nonneg_left r (sub_nonneg.mpr (h j))]

omit [Fintype I] in
theorem boost_product (S : Finset I) (x y z : I → ℝ)
    (n : ∀ i, 0 ≤ x i) (h : ∀ i, x i ≤ z i)
    (step : ∀ i ∈ S, x i + a*(y i-x i) ≤ z i) :
    S.prod x + a*(∑ i ∈ S, (y i-x i)*(S.erase i).prod x) ≤ S.prod z := by
  refine le_trans ?_ (one_change S x z n h)
  rw [mul_sum]
  apply add_le_add_right
  apply sum_le_sum
  intro i hi
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [step i hi])
    (prod_nonneg (fun _ _ => n _))

end FormalResearch.Discrete.Paths.Fan
