import FormalResearch.Quantum.LowerCoordinates

/-!
# Binary symmetric parameters and their dual

Write h(x) = 1+6x+x², with x the squared bias of a binary
symmetric channel. The dual y satisfies h(x)h(y) = 8. The ratio
α is rationalized to remain defined at the two endpoint channels.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

def h (x : ℝ) := 1+6*x+x^2
def width (x : ℝ) := x*(1-x)
def fac (x : ℝ) := (6+x)*(7+x)
def ratio (x y : ℝ) := 4*fac x/(3*h x*fac y)
def dualGap : ℝ := 2/9

structure Pair (x y : ℝ) : Prop where
  x0 : 0 ≤ x
  x1 : x ≤ 1
  y0 : 0 ≤ y
  y1 : y ≤ 1
  eq : h x * h y = 8

variable {x y z t : ℝ}

theorem Pair.flip (s : Pair x y) : Pair y x :=
  ⟨s.y0,s.y1,s.x0,s.x1,(mul_comm _ _).trans s.eq⟩

theorem h_low (a : 0 ≤ x) : 1 ≤ h x := by unfold h; nlinarith
theorem h_high (a : 0 ≤ x) (b : x ≤ 1) : h x ≤ 8 := by unfold h; nlinarith
theorem h_pos (a : 0 ≤ x) : 0 < h x := by linarith [h_low a]

theorem h_compare (a : 0 ≤ x) (b : 0 ≤ y) : h x ≤ h y ↔ x ≤ y := by
  have p : 0 < 6+x+y := by linarith
  unfold h
  constructor <;> intro t
  · by_contra! h
    linarith [mul_pos (sub_pos.mpr h) p]
  · linarith [mul_nonneg (sub_nonneg.mpr t) p.le]

theorem fac_low (a : 0 ≤ x) : 42 ≤ fac x := by unfold fac; nlinarith
theorem fac_high (a : 0 ≤ x) (b : x ≤ 1) : fac x ≤ 56 := by unfold fac; nlinarith
theorem fac_pos (a : 0 ≤ x) : 0 < fac x := by linarith [fac_low a]

theorem Pair.dual (s : Pair x y) : h y = 8 / h x := by
  exact (eq_div_iff (h_pos s.x0).ne').mpr ((mul_comm _ _).trans s.eq)

theorem Pair.antitone (s : Pair x y) (r : Pair z t) (xz : x ≤ z) : t ≤ y := by
  rw [← h_compare r.y0 s.y0,r.dual,s.dual]
  exact div_le_div_of_nonneg_left (by norm_num) (h_pos s.x0)
    ((h_compare s.x0 r.x0).mpr xz)

theorem Pair.ratio_pos (s : Pair x y) : 0 < ratio x y :=
  div_pos (mul_pos (by norm_num) (fac_pos s.x0))
    (mul_pos (mul_pos (by norm_num) (h_pos s.x0)) (fac_pos s.y0))

theorem Pair.product (s : Pair x y) : ratio x y * ratio y x = dualGap := by
  have a := (h_pos s.x0).ne'
  have b := (h_pos s.y0).ne'
  have c := (fac_pos s.x0).ne'
  have d := (fac_pos s.y0).ne'
  unfold ratio dualGap
  field_simp
  linarith [s.eq]

theorem Pair.width_eq (s : Pair x y) :
    h x * width y = 6*ratio x y * width x := by
  have a := (h_pos s.x0).ne'
  have b := (fac_pos s.y0).ne'
  have e (x : ℝ) : fac x * width x = (h x-1)*(8-h x) := by
    unfold h fac width
    ring
  unfold ratio
  field_simp
  have f : h x^2 * (fac y*width y) = 8*(fac x*width x) := by
    rw [e,e]
    rw [s.dual]
    field_simp
  linarith

theorem Pair.ratio_strict (s : Pair x y) (r : Pair z t) (xz : x < z) :
    ratio z t < ratio x y := by
  have ty := s.antitone r xz.le
  have dp := (h_compare s.x0 r.x0).mpr xz.le
  have ds : h x < h z := lt_of_not_ge (mt (h_compare r.x0 s.x0).mp (not_le.mpr xz))
  have dy : 6*(y-t) ≤ h y - h t := by
    unfold h
    nlinarith [r.y0]
  have dy' : 3*(h x*(y-t)) ≤ 4*(h z-h x) := by
    have e : h x * (h y-h t) = (h z-h x) * h t := by
      linarith [s.eq,r.eq]
    linarith [mul_le_mul_of_nonneg_left dy (h_pos s.x0).le,
      mul_le_mul_of_nonneg_left (h_high r.y0 r.y1) (sub_nonneg.mpr dp)]
  have fi (v : ℝ) : fac v = 41+7*v+h v := by unfold fac h; ring
  have den : 31*(h z-h x) ≤ h z*fac t - h x*fac y := by
    rw [fi,fi]
    linarith [s.eq,r.eq,mul_nonneg (sub_nonneg.mpr dp) r.y0]
  have num : 6*(fac z-fac x) ≤ 13*(h z-h x) := by
    unfold fac h
    nlinarith [s.x0]
  have up : h x * fac y ≤ 448 :=
    (mul_le_mul (h_high s.x0 s.x1) (fac_high s.y0 s.y1)
      (fac_pos s.y0).le (by norm_num)).trans (by norm_num)
  have dp' := sub_nonneg.mpr dp
  have a : (fac z-fac x)*(h x*fac y) ≤ (h z-h x)*1000 := by
    linarith [mul_le_mul_of_nonneg_right num
      (mul_nonneg (h_pos s.x0).le (fac_pos s.y0).le),
      mul_le_mul_of_nonneg_left up dp']
  have b : (h z-h x)*1000 < fac x*(h z*fac t - h x*fac y) := by
    linarith [mul_le_mul_of_nonneg_left den (fac_pos s.x0).le,
      mul_le_mul_of_nonneg_right (fac_low s.x0) dp']
  unfold ratio
  rw [div_lt_div_iff₀ (mul_pos (mul_pos (by norm_num) (h_pos r.x0)) (fac_pos r.y0))
    (mul_pos (mul_pos (by norm_num) (h_pos s.x0)) (fac_pos s.y0))]
  linarith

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
    norm_num [ratio,h,fac,dualGap] at t ⊢
    linarith
  · have t := a.ratio_anti s s.x0
    norm_num [ratio,h,fac] at t ⊢
    linarith

end FormalResearch.Quantum.Renyi.Lower
