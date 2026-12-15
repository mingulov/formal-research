import FormalResearch.Quantum.SeventhPhase

/-!
# Positivity of the seventh-order cone

The real and phase gaps are nonnegative by weighted Gram expansions.
The separate leading bound collects both chiral words into one
nonnegative quadratic form.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

structure Cone7 (A B : Sq ι) : Prop where
  a : 0 ≤ r₁ A B
  b : 0 ≤ r₂ A B
  c : 0 ≤ r₃ A B
  d : 0 ≤ r₄ A B
  e : 0 ≤ r₅ A B
  f : 0 ≤ r₆ A B
  g : 0 ≤ r₇ A B
  p : 0 ≤ chiral A B + 4*sI A B
  n : 0 ≤ chiral A B - 4*sI A B

theorem cone_seven (ha : A.PosSemidef) (hb : B.IsHermitian)
    (hp : (A+B).PosSemidef) (hn : (A-B).PosSemidef) : Cone7 A B := by
  obtain ⟨p,n⟩ := chiral_bound ha hb
  refine ⟨?_,?_,?_,?_,?_,?_,?_,p,n⟩
  · rw [← r_one ha.isHermitian hb]
    exact (weighted_gram ha _).1
  · rw [← r_two ha.isHermitian hb]
    exact (weighted_gram ha _).1
  · rw [← r_three ha.isHermitian hb]
    exact (weighted_gram ha _).1
  · rw [← r_four ha.isHermitian hb]
    exact (weighted_gram ha _).1
  · have t := add_nonneg (weighted_gram hp (B*A*A-B*B*A)).1
      (weighted_gram hn (B*A*A+B*B*A)).1
    rw [r_five ha.isHermitian hb] at t
    linarith
  · rw [← r_six ha.isHermitian hb]
    exact (weighted_gram ha _).1
  · have t := add_nonneg (weighted_gram hp (B*A*B-B*B*B)).1
      (weighted_gram hn (B*A*B+B*B*B)).1
    rw [r_seven ha.isHermitian hb] at t
    linarith

theorem seven_nonneg (ha : A.PosSemidef) (hb : B.IsHermitian) : 0 ≤ seven A B := by
  have a := (weighted_gram ha (A*A*B)).1
  have c := (weighted_gram ha (A*B*A)).1
  have d := (weighted_gram ha (A*B*B)).1
  have f := (weighted_gram ha (B*B*A)).1
  have g := (weighted_gram ha (B*A*B)).1
  have p := (weighted_gram ha (B*A*A+B*B*B)).1
  rw [r_sum ha.isHermitian hb] at p
  simp only [conjTranspose_mul,ha.isHermitian.eq,hb.eq,← Matrix.mul_assoc,
    rotate_baaaaab,rotate_abaaaba,rotate_bbaaabb,rotate_abbabba,rotate_bababab]
    at a c d f g
  unfold seven sA sB sC sD sE sF sG sH
  unfold sB sE sH at p
  linarith

end FormalResearch.Quantum.Renyi
