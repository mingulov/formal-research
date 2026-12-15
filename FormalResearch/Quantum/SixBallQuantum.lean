import FormalResearch.Quantum.SixRows

/-!
# The centered ball is necessary on every quantum input

Use both pictures but no class restriction. The Walsh constraints
are homogeneous, so all denominators clear with the positive price.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


theorem Side.raw_d4 {p : ℝ} (s : Side A B p) :
    0 ≤ (portrait A B).walsh.x-2*(portrait A B).walsh.y+(portrait A B).walsh.z := by
  have g := s.window.reverse.y
  simp only [Spectrum.dilate] at g
  apply nonneg_of_mul_nonneg_right _ (one_div_pos.mpr s.pos)
  linarith

theorem Side.raw_d8 {p : ℝ} (s : Side A B p) :
    0 ≤ (portrait A B).walsh.u-4*(portrait A B).walsh.v+3*(portrait A B).walsh.w := by
  have g := s.window.reverse.gap
  simp only [Spectrum.dilate] at g
  apply nonneg_of_mul_nonneg_right _ (one_div_pos.mpr s.pos)
  linarith

theorem Side.rows {t : ℝ} (s : Side A B (h t)) (a : 1/2 ≤ t) (b : t ≤ 1) :
    (delta (portrait A B) t).Rows (width t) := by
  have p := s.positive_delta (show 0 ≤ t by linarith)
  have f := delta_recover (portrait A B) t s.norm s.portrait_cost
  refine ⟨row_a0 p a b ?_,row_a1 p a b ?_,row_b1 p a b ?_,?_,?_,row_d4 a b ?_,row_d8 a ?_⟩
  · rw [f]; exact s.body.even _ _ _
  · rw [f]; exact s.body.even _ _ _
  · rw [f]; exact s.body.odd _ _ _
  · have g := s.body.left
    rw [← f] at g
    simp only [spread] at g
    unfold width
    linarith
  · have g : 0 ≤ (portrait A B).v-(portrait A B).w+(portrait A B).y-(portrait A B).z :=
      s.cone.f
    rw [← f] at g
    simp only [spread] at g
    linarith
  · rw [f]; exact s.raw_d4
  · rw [f]; exact s.raw_d8

theorem Side.ball {t : ℝ} (s : Side A B (h t)) (a : 1/2 ≤ t) (b : t ≤ 1) :
    let l := delta (portrait A B) t
    energy l + loss l ≤ width t*(30*l.a+l.b) := by
  have n : 0 ≤ t := by linarith
  exact (s.rows a b).ball (s.positive_delta n) (mul_nonneg n (sub_nonneg.mpr b))

end FormalResearch.Quantum.Renyi.Lower.Six
