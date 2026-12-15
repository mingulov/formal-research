import FormalResearch.Quantum.LowerFiveCoordinates

/-!
# The fifth-order duality circle

Use c(x)=1/(1+x). Then c(x)²+c(y)²=5/4 on the dual curve,
and the needed ratio is a quotient of two quadratic polynomials.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Five
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def h (x : ℝ) := 1+10*x+5*x^2
def circle (x : ℝ) := 1/(1+x)
def fac (u : ℝ) := (1+u)*(1+2*u)
def ratio (x y : ℝ) := fac (circle x)/(2*fac (circle y))
def dualGap : ℝ := 1/4

structure Pair (x y : ℝ) : Prop where
  x0 : 0 ≤ x
  x1 : x ≤ 1
  y0 : 0 ≤ y
  y1 : y ≤ 1
  eq : h x * h y = 16

variable {x y z t : ℝ}

theorem Pair.flip (s : Pair x y) : Pair y x :=
  ⟨s.y0,s.y1,s.x0,s.x1,(mul_comm _ _).trans s.eq⟩

theorem h_low (a : 0 ≤ x) : 1 ≤ h x := by unfold h; nlinarith
theorem h_high (a : 0 ≤ x) (b : x ≤ 1) : h x ≤ 16 := by unfold h; nlinarith
theorem h_pos (a : 0 ≤ x) : 0 < h x := by linarith [h_low a]

theorem h_compare (a : 0 ≤ x) (b : 0 ≤ y) : h x ≤ h y ↔ x ≤ y := by
  have p : 0 < 10+5*x+5*y := by linarith
  unfold h
  constructor <;> intro t
  · by_contra! h
    linarith [mul_pos (sub_pos.mpr h) p]
  · linarith [mul_nonneg (sub_nonneg.mpr t) p.le]

theorem Pair.dual (s : Pair x y) : h y = 16 / h x := by
  exact (eq_div_iff (h_pos s.x0).ne').mpr ((mul_comm _ _).trans s.eq)

theorem Pair.antitone (s : Pair x y) (r : Pair z t) (xz : x ≤ z) : t ≤ y := by
  rw [← h_compare r.y0 s.y0,r.dual,s.dual]
  exact div_le_div_of_nonneg_left (by norm_num) (h_pos s.x0)
    ((h_compare s.x0 r.x0).mpr xz)

theorem circle_pos (a : 0 ≤ x) : 0 < circle x := by unfold circle; positivity
theorem fac_pos (a : 0 ≤ x) : 0 < fac (circle x) := by
  have h := circle_pos a
  unfold fac
  positivity

theorem Pair.unit (s : Pair x y) : (circle x)^2+(circle y)^2 = 5/4 := by
  have a := s.x0
  have b := s.y0
  have e := s.eq
  unfold h at e
  unfold circle
  field_simp
  linarith

theorem Pair.ratio_pos (s : Pair x y) : 0 < ratio x y :=
  div_pos (fac_pos s.x0) (mul_pos (by norm_num) (fac_pos s.y0))

theorem Pair.product (s : Pair x y) : ratio x y * ratio y x = dualGap := by
  have c := fac_pos s.x0
  have d := fac_pos s.y0
  unfold ratio dualGap
  field_simp
  norm_num

theorem Pair.width_eq (s : Pair x y) :
    h x * width y = 8*ratio x y * width x := by
  have a := h_pos s.x0
  have b := fac_pos s.y0
  have e {u : ℝ} (p : 0 ≤ u) :
      5*(4+h u)*fac (circle u)*width u = (h u-1)*(16-h u) := by
    unfold h fac circle width
    field_simp
    ring
  have r : 5*(4+h x)*(h x*fac (circle y)*width y) = 4*((h x-1)*(16-h x)) := by
    have q := e s.y0
    rw [s.dual] at q
    field_simp at q
    linarith
  unfold ratio
  field_simp
  apply mul_left_cancel₀ (by positivity : 5*(4+h x) ≠ 0)
  linarith [e s.x0]

theorem fac_strict {u v : ℝ} (a : 0 ≤ u) (b : u < v) : fac u < fac v := by
  unfold fac
  nlinarith

theorem Pair.ratio_strict (s : Pair x y) (r : Pair z t) (xz : x < z) :
    ratio z t < ratio x y := by
  have ty := s.antitone r xz.le
  have u : circle z < circle x :=
    one_div_lt_one_div_of_lt (by linarith [s.x0]) (by linarith)
  have v : circle y ≤ circle t :=
    one_div_le_one_div_of_le (by linarith [r.y0]) (by linarith)
  have w : fac (circle y) ≤ fac (circle t) := by
    rcases v.eq_or_lt with q|q
    · exact le_of_eq (congrArg fac q)
    · exact (fac_strict (circle_pos s.y0).le q).le
  exact lt_of_le_of_lt (div_le_div_of_nonneg_left (fac_pos r.x0).le
    (mul_pos (by norm_num) (fac_pos s.y0)) (by linarith))
    (div_lt_div_of_pos_right (fac_strict (circle_pos r.x0).le u)
      (mul_pos (by norm_num) (fac_pos s.y0)))

theorem Pair.ratio_anti (s : Pair x y) (r : Pair z t) (xz : x ≤ z) :
    ratio z t ≤ ratio x y := by
  rcases xz.eq_or_lt with q|q
  · have e := le_antisymm (s.antitone r q.le) (r.antitone s q.ge)
    rw [q,e]
  · exact (s.ratio_strict r q).le

theorem Pair.range (s : Pair x y) : dualGap ≤ ratio x y ∧ ratio x y ≤ 1 := by
  have a : Pair 0 1 := by constructor <;> norm_num [h]
  constructor
  · have t := s.ratio_anti a.flip s.x1
    norm_num [ratio,h,fac,circle,dualGap] at t ⊢
    linarith
  · have t := a.ratio_anti s s.x0
    norm_num [ratio,h,fac,circle] at t ⊢
    linarith

end FormalResearch.Quantum.Renyi.Lower.Five
