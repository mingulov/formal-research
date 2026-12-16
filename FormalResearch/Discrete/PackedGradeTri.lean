import FormalResearch.Discrete.PackedGradeBase

/-!
# Odd degree drops under reflection; two differences along a ternary line
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {V : Type} [AddCommGroup V] {m n : ℕ} {f : V → Trice}

theorem grade_reflect (p : Grade (m+1) f) {a : V}
    (h : ∀ x, f (a-x) = (-1:Trice)^m * f x) : Grade m f := by
  induction m generalizing f a with
  | zero =>
    intro x y
    let u := y-x
    have b : slide u f (a-u-x) = -slide u f x := by
      rw [slide,slide,show a-u-x+u = a-x by abel,show a-u-x = a-(x+u) by abel,
        h,h,pow_zero,one_mul,one_mul,neg_sub]
    rw [p u (a-u-x) x] at b
    have z : ∀ t : Trice, t = -t → t = 0 := by decide
    have e := sub_eq_zero.mp (z _ b)
    rw [show x+u=y by unfold u; abel] at e
    exact e.symm
  | succ m ih =>
    intro u
    apply ih (p u) (a:=a-u)
    intro x
    rw [slide,slide,show a-u-x+u = a-x by abel,show a-u-x = a-(x+u) by abel,h,h,pow_succ]
    ring

def tri (u : V) (f : V → Trice) (x : V) := f (x+u) + f x + f (x-u)

theorem tri_slide (u : V) :
    tri u f = fun x => slide u (slide u f) (x+ -u) := by
  funext x
  simp only [tri,slide,neg_add_cancel_right,sub_eq_add_neg]
  have z : (3:Trice)=0 := by decide
  calc
    _ = f (x+u) + -(f x) + -(f x + -(f (x+ -u))) + 3*f x := by ring
    _ = _ := by rw [z,zero_mul,add_zero]

theorem tri_grade (u : V) (p : Grade m f) : Grade (m-2) (tri u f) := by
  rw [tri_slide]
  have q := grade_mono p (show m ≤ m-2+2 by omega)
  exact grade_shift (q u u) _

theorem tri_zero (u : V) (p : Grade 1 f) : tri u f = fun _ => 0 := by
  rw [tri_slide]
  funext x
  exact sub_eq_zero.mpr (p u _ _)

theorem grade_pair (p : Grade m f) :
    Grade (2*(m/2)) (fun v => f v + f (-v) + f 0) := by
  have q := grade_add (grade_add p (grade_pull p (fun x => -x)
    (by intro x y; abel))) (grade_const (V:=V) (f 0) m)
  by_cases h : m % 2 = 0
  · exact grade_mono q (by omega)
  apply grade_reflect (a:=0) (grade_mono q (by omega))
  intro x
  rw [zero_sub,neg_neg,pow_mul,neg_sq,one_pow,one_pow,one_mul]
  abel

end FormalResearch.Discrete.Tight.Packed
