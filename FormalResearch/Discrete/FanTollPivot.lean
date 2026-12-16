import FormalResearch.Discrete.FanTollSharp

/-!
# Exact half-area squares: the quadratic bottleneck
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {s q : Law V} {H : Finset V} {u : ℝ} {m M : ℕ}

variable {x r y t : ℕ}

/-- Here r=2^a−1 and x counts the excess of restricted rows over
half the order. Eliminating the column count first leaves a strict
quadratic inequality. Keeping strictness is essential. -/
theorem toll_pivot (p : 1 ≤ r) (g : r*(x^2+m) < x*(m+1)) :
    r < x ∧ 4*r^2 ≤ m+1 := by
  have j : r < x := by
    by_contra! u
    have h : x ≤ r*x^2 := by
      exact (show x ≤ x^2 by nlinarith).trans
        (Nat.le_mul_of_pos_left _ p)
    nlinarith only [h,g,Nat.mul_le_mul_right m u]
  refine ⟨j,?_⟩
  by_contra! v
  have a : m+2 ≤ 4*r^2 := by omega
  have l : 4*r^2*x+2*r ≤ r*x^2+4*r^3+x := by
    rcases le_or_gt (2*r) x with b|b
    · have s : 4*r*x ≤ x^2+4*r^2 := by
        have d : (0:ℤ) ≤ (x-2*(r:ℤ))^2 := sq_nonneg _
        zify
        nlinarith only [d]
      linarith only [b,Nat.mul_le_mul_left r s]
    have t : 4*r*x+2*r ≤ x^2+4*r^2+x := by
      have u := mul_nonneg (show (0:ℤ) ≤ 2*(r:ℤ)-x by omega)
        (show (0:ℤ) ≤ 2*(r:ℤ)-x-1 by omega)
      zify
      linarith only [u]
    linarith only [Nat.mul_le_mul_left r t,cut_factor _ _ _ _ p b.le]
  have e := cut_factor _ _ _ _ j.le a
  linarith only [g,l,e]

end FormalResearch.Discrete.Paths.Fan
