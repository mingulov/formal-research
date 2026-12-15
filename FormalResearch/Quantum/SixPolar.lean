import FormalResearch.Quantum.SixBallQuantum

/-!
# Polarizing the centered estimate

A sum of six squares controls the cross term. In particular a
zero-width profile has zero pairing against every partner.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


theorem energy_squares (l : Offset) :
    energy l = 29*l.a^2+(l.a-l.b)^2+l.b^2/15+2*l.c^2+2*l.e^2+
      (5*l.c+3*l.d)^2/40+(5*l.e+3*l.f)^2/40 := by
  unfold energy score
  ring

theorem energy_nn (l : Offset) : 0 ≤ energy l := by
  rw [energy_squares]
  positivity

theorem loss_nn (l : Offset) : 0 ≤ loss l := by unfold loss; positivity

theorem loss_zero {l : Offset} (e : loss l = 0) : l.a = 0 ∧ l.b = 0 := by
  unfold loss at e
  constructor <;> nlinarith [sq_nonneg l.a,sq_nonneg l.b]

theorem energy_zero {l : Offset} (e : energy l ≤ 0) :
    l = ⟨0,0,0,0,0,0⟩ := by
  rw [energy_squares] at e
  have n := sq_nonneg (l.a-l.b)
  have f := sq_nonneg (5*l.c+3*l.d)
  have g := sq_nonneg (5*l.e+3*l.f)
  have v := sq_nonneg l.a
  have w := sq_nonneg l.b
  have z := sq_nonneg l.c
  have u := sq_nonneg l.e
  have a : l.a = 0 := by nlinarith
  have b : l.b = 0 := by nlinarith
  have c : l.c = 0 := by nlinarith
  have i : l.e = 0 := by nlinarith
  rw [a,b,c,i] at e
  have d : l.d = 0 := by nlinarith [sq_nonneg l.d,sq_nonneg l.f]
  have j : l.f = 0 := by nlinarith [sq_nonneg l.d,sq_nonneg l.f]
  cases l
  simp_all only

set_option maxHeartbeats 1300000 in
theorem score_cs (l r : Offset) (x y : ℝ) :
    2*x*y*score l r ≤ y^2*energy l+x^2*energy r := by
  have z := energy_nn ⟨y*l.a-x*r.a,y*l.b-x*r.b,y*l.c-x*r.c,y*l.d-x*r.d,
    y*l.e-x*r.e,y*l.f-x*r.f⟩
  simp only [energy,score] at z ⊢
  linarith

end FormalResearch.Quantum.Renyi.Lower.Six
