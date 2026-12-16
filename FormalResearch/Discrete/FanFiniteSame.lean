import FormalResearch.Discrete.FanFiniteBudgetPower

/-!
# A diagonal restriction retains the full power sum before the first pin
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

def finiteMatch (v w : V) : ℝ := if w = v then 1 else 0

omit [Fintype V] in
theorem finite_match_nn (v w : V) : 0 ≤ finiteMatch v w := by
  unfold finiteMatch; split <;> norm_num

theorem finite_match_mean (q : Law V) (v : V) : q.av (finiteMatch v) = q.p v :=
  q.mass_single _

theorem finite_same (q : Law V) (v : V) (J : Finset I) :
    (iid I q).av (overlapProd J (finiteMatch v)) = q.p v ^ J.card := by
  rw [iid,overlap_prod_avg,prod_const,finite_match_mean]

theorem finite_pinned_same (p : Fin 2 → Law V) (v : V) (J : Finset I)
    (T : Scope 2 I) (z : Assignment 2 I V) :
    (block (brushPinned p T z 0)).av (overlapProd J (finiteMatch v)) =
      (p 0).p v ^ (J.card-(J ∩ T 0).card) * overlapProd (J ∩ T 0) (finiteMatch v) (z 0) := by
  let S := J ∩ T 0
  have e : S ⊆ J := inter_subset_left
  rw [overlap_prod_avg,← prod_sdiff e,← card_sdiff_of_subset e,← prod_const]
  apply congrArg₂ (· * ·)
  · apply prod_congr rfl
    intro i hi
    obtain ⟨u,w⟩ := mem_sdiff.mp hi
    simp [brushPinned,show i ∉ T 0 from fun b => w (mem_inter.mpr ⟨u,b⟩),finite_match_mean]
  apply prod_congr rfl
  intro i hi
  rw [brushPinned,if_pos (mem_inter.mp hi).2,brush_eval]

omit [Fintype V] [Fintype I] [DecidableEq I] in
theorem finite_pinned_zero {v : V} {y : I → V} (s : i ∈ S) (e : v ≠ y i) :
    overlapProd S (finiteMatch v) y = 0 := prod_eq_zero s (by simp [finiteMatch,Ne.symm e])

theorem finite_mixed (n : 0 ≤ α) (u : 0 ≤ β) (k₁ : k ≤ d)
    (s : α^d ≤ C) (w : β^d ≤ C) :
    α^k*β^(d-k) ≤ C := by
  rcases le_total α β with h|h
  · refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ n h k) (pow_nonneg u _)) ?_
    rw [← pow_add,Nat.add_sub_of_le k₁]
    exact w
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u h _) (pow_nonneg n k)) ?_
  rw [← pow_add,Nat.add_sub_of_le k₁]
  exact s

end FormalResearch.Discrete.Paths.Fan
