import FormalResearch.Discrete.FanOverlapTest

/-!
# A width scale interpolating between one and two
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b t k n : ℕ} {P Q C K δ θ x m : ℝ}

/-- q = 1/(2−x), x the positive t-th root of δ. -/
def overlapGauge (δ K : ℝ) (t a b : ℕ) :=
  ∃ x Q : ℝ, 0 < x ∧ x < 1 ∧ x^t = δ ∧ Q*(2-x) = 1 ∧
    (b:ℝ)*Q^(a-t) ≤ K*t

theorem overlap_root (ht : 1 ≤ t) (n : 0 < m) (l : m < 1) :
    ∃ x Q : ℝ, 0 < x ∧ x < 1 ∧ x^t = m ∧ Q*(2-x) = 1 := by
  let x := m ^ ((t:ℝ)⁻¹)
  have v : (0:ℝ) < t := by positivity
  have r : x < 1 := Real.rpow_lt_one n.le l (by positivity)
  exact ⟨x,(2-x)⁻¹,Real.rpow_pos_of_pos n _,r,Real.rpow_inv_natCast_pow n.le (by omega),
    inv_mul_cancel₀ (by linarith)⟩

theorem overlap_pivot (u : 0 < x) (v : x < 1) (e : Q*(2-x) = 1) :
    1/2 < Q ∧ Q < 1 ∧ x ≤ Q := by
  have h : Q = 1/(2-x) := (eq_div_iff (by linarith)).mpr e
  rw [h]
  have g : 0 < 2-x := by linarith
  exact ⟨(lt_div_iff₀ g).mpr (by linarith),(div_lt_iff₀ g).mpr (by linarith),
    (le_div_iff₀ g).mpr (by nlinarith only [sq_nonneg (x-1)])⟩

theorem overlap_width (ht : 1 ≤ t) (u : 0 < x) (v : x < 1) (e : Q*(2-x) = 1)
    (w : x^t = m) (l : m ≤ 1/16) : m/t ≤ 1-Q := by
  have g := (overlap_pivot u v e).1
  have n : (0:ℝ) < t := by positivity
  have p := tangent (by norm_num : (0:ℝ) ≤ 1) u.le t
  rw [one_pow,one_pow,w] at p
  apply (div_le_iff₀ n).mpr
  have z : (1-Q) = Q*(1-x) := by linarith only [e]
  rw [z]
  linarith only [mul_le_mul_of_nonneg_left g.le (mul_nonneg (sub_nonneg.mpr v.le) n.le),p,l]

theorem overlap_lipschitz {y : ℝ} (nx : 0 ≤ x) (ny : 0 ≤ y) (hy : y ≤ 1)
    (a : 0 ≤ m) (z : (t:ℝ)*(y-x) ≤ m) : y^t ≤ x^t + m := by
  rcases le_total y x with r|r
  · exact (pow_le_pow_left₀ ny r t).trans (le_add_of_nonneg_right a)
  have p := tangent ny nx t
  have q := mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) t)
    (pow_le_one₀ (n:=t-1) ny hy)
  linarith only [p,z,mul_le_mul_of_nonneg_right q (sub_nonneg.mpr r)]

end FormalResearch.Discrete.Paths.Fan
