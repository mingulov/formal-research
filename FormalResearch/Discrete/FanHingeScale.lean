import FormalResearch.Discrete.FanHingeTangent

/-!
# The quadratic window in copy count
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {u v t s x y z g H B T N Z F q Y X c r : ℝ}
variable {bs ds : ℕ → ℕ} {o : Bool}

def hingeGap (b d : ℕ) (y : ℝ) := d*log y-log (mesaB b d)
def hingeBeta (a : ℕ) (y : ℝ) :=
  ((2^a-1:ℕ):ℝ)*y/(2+((2^a-1:ℕ):ℝ)*y)

theorem hinge_beta (a : ℕ) (p : 0 < y) :
    0 ≤ hingeBeta a y ∧ hingeBeta a y ≤ 1 := by
  unfold hingeBeta
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (le_add_of_nonneg_left (by norm_num))⟩

theorem hinge_window (k : 1 ≤ d) (n : q= -(d*x)) (l : q^2 ≤ d) :
    |x| ≤ 1 := by
  have h : (1:ℝ) ≤ d := by exact_mod_cast k
  have i := zero_lt_one.trans_le h
  have j : x^2 ≤ 1 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos i)
    rw [n] at l
    linarith only [l,mul_le_mul_of_nonneg_left h i.le]
  exact abs_le.mpr ⟨by nlinarith only [j],by nlinarith only [j]⟩

theorem hinge_square (l : q^2 ≤ d) (p : 0 < c) :
    |q| ≤ c*d+1/(4*c) := by
  rw [add_comm (c*d),← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (2*c*|q|-1),mul_le_mul_of_nonneg_left
    (show |q|^2 ≤ d by rwa [sq_abs]) (sq_nonneg c)]

end FormalResearch.Discrete.Paths.Fan
