import FormalResearch.Discrete.FanOverlapHingeClass

/-!
# An exponential separation, with a polynomial-factor critical obstruction
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b t k n : ℕ} {P Q C K δ θ x m : ℝ}

theorem hinge_escape (d : ℕ) (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, (2:ℝ)^m ≤ (n+1:ℝ)*m^d → ¬ Universal (hinge m n) C := by
  obtain ⟨u,v,_,_⟩ := overlap_margin C
  let r := 2-overlapMargin C
  have h : 0 ≤ r/2 := by unfold r; linarith only [v]
  have k : r/2 < 1 := by unfold r; linarith only [u]
  have w := (tendsto_pow_const_mul_const_pow_of_lt_one d h k).const_mul (overlapScale C)
  rw [mul_zero] at w
  filter_upwards [w.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with m hm
  intro n b z
  change overlapScale C * ((m:ℝ)^d * (r/2)^m) < 1 at hm
  rw [div_pow,← mul_div_assoc,← mul_div_assoc,div_lt_one (by positivity)] at hm
  have y : (n:ℝ)+1 ≤ overlapScale C * r^m := hinge_force z
  linarith only [hm,b,mul_le_mul_of_nonneg_right y (show 0 ≤ (m:ℝ)^d by positivity)]

/-- Dividing the critical exponential by any fixed polynomial is not enough. -/
theorem hinge_polynomial (d : ℕ) (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, Universal (unhinge m (2^m/m^d)) 1 ∧
      ¬ Universal (hinge m (2^m/m^d)) C := by
  filter_upwards [hinge_escape d C,eventually_ge_atTop 1] with m h hm
  refine ⟨unhinge_unit _ _,h _ ?_⟩
  have n : 0 < m^d := by positivity
  have v : 2^m < (2^m/m^d + 1)*m^d :=
    (Nat.div_lt_iff_lt_mul n).mp (Nat.lt_succ_self _)
  exact_mod_cast v.le

/-- A fixed subcritical base already permits exponential separation. -/
theorem hinge_exponential :
    ∃ C : ℝ, ∀ k : ℕ, Universal (unhinge (2*k) (3^k)) 1 ∧
      Universal (hinge (2*k) (3^k)) C := by
  refine ⟨overlapPrice (1/4) 2,?_⟩
  intro k
  have n : 2*k+1 ≤ 3^k := by
    induction k with
    | zero => norm_num
    | succ k ih => rw [pow_succ]; omega
  refine ⟨unhinge_unit _ _,hinge_bound (by omega) (by norm_num) (by norm_num) (by norm_num) ?_⟩
  push_cast
  rw [pow_mul]
  have u := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3)
    (by norm_num : (3:ℝ) ≤ (2-1/4)^2) k
  linarith only [u,one_le_pow₀ (n:=k) (by norm_num : (1:ℝ) ≤ 3)]

end FormalResearch.Discrete.Paths.Fan
