import FormalResearch.Discrete.PackedGradeSharp
import Mathlib.Tactic.LinearCombination

/-!
# One unrestricted ternary side check cannot remove all nine-point planes
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

/-- Three parallel lines have the same pattern of vanishing when
no nonconstant line has zero sum. -/
theorem grade_parallel {a b c : Trice} (p : a = 0 ↔ b = 0) (q : a = 0 ↔ c = 0) :
    a^2 + b^2 + c^2 = 0 :=
  (show ∀ x y z : Trice, (x=0 ↔ y=0) → (x=0 ↔ z=0) → x^2+y^2+z^2=0 by decide) _ _ _ p q

/-- In the 3 by 3 grid every unordered pair is counted exactly once,
every site four times. Thus the energy of the twelve lines is the
square of the total modulo three. -/
theorem grade_energy (a b c d e f g h i : Trice) :
    (a+b+c+d+e+f+g+h+i)^2 =
      ((a+b+c)^2 + (d+e+f)^2 + (g+h+i)^2) +
      ((a+d+g)^2 + (b+e+h)^2 + (c+f+i)^2) +
      ((a+e+i)^2 + (b+f+g)^2 + (c+d+h)^2) +
      ((a+f+h)^2 + (b+d+i)^2 + (c+e+g)^2) := by
  conv_lhs =>
    rw [← add_zero ((a+b+c+d+e+f+g+h+i)^2),
      ← zero_mul (a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2+i^2),← show (3:Trice)=0 by decide]
  ring

variable {K : Type} [Field K] [CharP K 3] [Fintype K]

omit [CharP K 3] [Fintype K] in
theorem grade_direction (g : K → Trice)
    (h : ∀ x u, u ≠ 0 → tri u g x ≠ 0) (u x : K) :
    tri u g x = 0 ↔ u = 0 := by
  constructor
  · exact fun e => Classical.byContradiction fun z => h _ _ z e
  rintro rfl
  rw [tri,add_zero,sub_zero,show g x + g x + g x = 3 * g x by ring,
    show (3:Trice)=0 by decide,zero_mul]

omit [CharP K 3] [Fintype K] in
theorem grade_rays (g : K → Trice) (h : ∀ x u, u ≠ 0 → tri u g x ≠ 0)
    (u x y : K) : (tri u g 0)^2 + (tri u g x)^2 + (tri u g y)^2 = 0 :=
  grade_parallel ((grade_direction g h _ _).trans (grade_direction g h _ _).symm)
    ((grade_direction g h _ _).trans (grade_direction g h _ _).symm)

omit [Fintype K] in
theorem grade_quad (g : K → Trice) (h : ∀ x u, u ≠ 0 → tri u g x ≠ 0) :
    PlaneQuad (fun u => tri u g 0) := by
  intro x y
  have p := grade_rays g h y x (-x)
  have q := grade_rays g h x y (-y)
  have r := grade_rays g h (x+y) y (-y)
  have s := grade_rays g h (x-y) y (-y)
  have a := grade_energy (g 0) (g y) (g (-y)) (g x) (g (x+y)) (g (x-y))
    (g (-x)) (g (-(x-y))) (g (-(x+y)))
  simp only [tri,zero_add,zero_sub,
    show -x+y=-(x-y) by abel,show -x-y=-(x+y) by abel,
    show y+x=x+y by abel,show y-x=-(x-y) by abel,
    show -y+x=x-y by abel,show -y-x=-(x+y) by abel,
    show y+(x+y)=x-y by rw [show y+(x+y)=x+(y+y) by abel,plane_double]; abel,
    show y-(x+y)=-x by abel,
    show -y+(x+y)=x by abel,
    show -y-(x+y)=-(x-y) by rw [show -y-(x+y)=-(x+(y+y)) by abel,plane_double]; abel,
    show y+(x-y)=x by abel,
    show y-(x-y)=-(x+y) by rw [show y-(x-y)=y+y-x by abel,plane_double]; abel,
    show -y+(x-y)=x+y by rw [show -y+(x-y)=x-(y+y) by abel,plane_double]; abel,
    show -y-(x-y)=-x by abel] at p q r s ⊢
  have t : (g 0 + g y + g (-y) + g x + g (x+y) + g (x-y) + g (-x) +
      g (-(x-y)) + g (-(x+y)))^2 = 0 := by
    rw [a]
    linear_combination p + q + r + s
  have b := sq_eq_zero_iff.mp t
  have z : 3 * g 0 = 0 := by rw [show (3:Trice)=0 by decide,zero_mul]
  linear_combination b + z

theorem grade_line (g : K → Trice) (n : 9 < Fintype.card K) :
    ∃ x u : K, u ≠ 0 ∧ tri u g x = 0 := by
  by_contra! h
  obtain ⟨u,c,a⟩ := plane_isotropic _ (grade_quad g h) n
  exact h 0 _ c a

end FormalResearch.Discrete.Tight.Packed
