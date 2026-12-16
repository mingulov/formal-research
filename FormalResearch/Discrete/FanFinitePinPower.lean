import FormalResearch.Discrete.FanFiniteSame

/-!
# Charging all later pins via a single label after the first pin
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {q : Law V} {H : V → Prop}

omit [Fintype I] [DecidableEq I] in
theorem finite_pin_power (n : 0 ≤ α) (c : 1 ≤ C)
    (s : α^d ≤ C*finitePower q H d) (l : S.card ≤ d) (y : I → V) :
    α^S.card * (∑ v ∈ univ.filter H,
      q.p v ^ (d-S.card) * overlapProd S (finiteMatch v) y) ≤ C*finitePower q H d := by
  have a := le_mul_of_one_le_left (finite_power_nn q H d) c
  rcases S.eq_empty_or_nonempty with e | ⟨i,u⟩
  · simpa [e,overlapProd,finitePower] using a
  by_cases h : y i ∈ univ.filter H
  · rw [sum_eq_single_of_mem _ h]
    · have b : q.p (y i) ^ d ≤ finitePower q H d :=
        single_le_sum (f:=fun v => q.p v ^ d) (fun _ _ => pow_nonneg (q.nn _) _) h
      have z : overlapProd S (finiteMatch (y i)) y ≤ 1 :=
        prod_le_one (fun _ _ => finite_match_nn ..)
          (fun _ _ => by unfold finiteMatch; split <;> norm_num)
      rw [← mul_assoc]
      exact (mul_le_of_le_one_right (mul_nonneg (pow_nonneg n _) (pow_nonneg (q.nn _) _)) z).trans
        (finite_mixed n (q.nn _) l s (b.trans a))
    intro v _ w
    rw [finite_pinned_zero u w,mul_zero]
  rw [sum_eq_zero,mul_zero]
  · exact (finite_power_nn ..).trans a
  intro v hv
  have w : v ≠ y i := by intro r; exact h (r ▸ hv)
  rw [finite_pinned_zero u w,mul_zero]

end FormalResearch.Discrete.Paths.Fan
