import FormalResearch.Quantum.SixCenterForms

/-!
# Unnormalized Walsh supports

All the reflected tests are linear in the profile. We can clear
the common scale once and work with the raw Walsh transform.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def triple3 (l : Spectrum) := l.u-2*l.v+l.w

theorem Side.triple3 {p : ℝ} (s : Side A B p) : 0 ≤ Six.triple3 (portrait A B).walsh := by
  have g : 0 ≤ Six.triple3 (portrait (dualA A B p) (dualB A B p)) := s.dual.cone.c
  rw [s.normalized_walsh] at g
  simp only [Six.triple3,Spectrum.dilate] at g
  apply nonneg_of_mul_nonneg_right _ (one_div_pos.mpr s.pos)
  unfold Six.triple3
  linarith

theorem Side.walsh_cubic {p : ℝ} (s : Side A B p) (a b c : ℝ) :
    0 ≤ cubicGram (portrait A B).walsh a b c := by
  have g := s.window.reverse.even a b c
  simp only [cubicGram,Spectrum.dilate] at g
  apply nonneg_of_mul_nonneg_right _ (one_div_pos.mpr s.pos)
  unfold cubicGram
  linarith

theorem Side.walsh_reverse {p : ℝ} (s : Side A B p) (a b c : ℝ) :
    0 ≤ reverseGram (portrait A B).walsh a b c := by
  have g := s.window.reverse.odd a b c
  simp only [reverseGram,Spectrum.dilate] at g
  apply nonneg_of_mul_nonneg_right _ (one_div_pos.mpr s.pos)
  unfold reverseGram
  linarith

structure Sector (l : Offset) (t : ℝ) : Prop where
  positive : l.Positive
  left : 0 ≤ gap5 l (width t)
  right : 0 ≤ sGap l
  a1 : 0 ≤ cubicGram (spread l t) (-3*t) 1 1
  d3 : 0 ≤ triple3 (spread l t).walsh
  d8 : 0 ≤ (spread l t).walsh.u-4*(spread l t).walsh.v+3*(spread l t).walsh.w
  even : ∀ a b c, 0 ≤ cubicGram (spread l t).walsh a b c
  odd : ∀ a b c, 0 ≤ reverseGram (spread l t).walsh a b c

theorem Side.sector {t : ℝ} (s : Side A B (h t)) (a : 0 ≤ t) :
    Sector (delta (portrait A B) t) t := by
  have f := delta_recover (portrait A B) t s.norm s.portrait_cost
  refine ⟨s.positive_delta a,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [s.gap5]
    exact mul_nonneg (by norm_num) s.cone.e
  · have g := s.cone.f
    simp only [sGap,delta,portrait]
    unfold g₆ at g
    linarith
  · rw [f]; exact s.body.even _ _ _
  · rw [f]; exact s.triple3
  · rw [f]; exact s.raw_d8
  · rw [f]; exact s.walsh_cubic
  · rw [f]; exact s.walsh_reverse

end FormalResearch.Quantum.Renyi.Lower.Six
