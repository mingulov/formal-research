import FormalResearch.Quantum.SixHalfBall
import FormalResearch.Quantum.SixHalfComm

/-!
# Equality at the common midpoint

Here the two classical extremizers have identical objective values,
but the alternative is a union, not the intersection of their shapes.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {p q r x y : ℝ}

theorem mid_pos : 0 < sqrt (32:ℝ) := by positivity

theorem mid_div : 32/sqrt (32:ℝ) = sqrt 32 := by
  rw [div_eq_iff mid_pos.ne',← sq,sq_sqrt (by norm_num)]

theorem mid_joint (r : ℝ) : 32*r/(sqrt 32*sqrt 32) = r := by
  rw [← sq,sq_sqrt (by norm_num)]
  ring

theorem Side.center_comm (s : Side A B (h midpoint))
    (e : gain (delta (portrait A B) midpoint) midpoint midpoint = 0) :
    Commute A B ∨ Commute (dualA A B (h midpoint)) (dualB A B (h midpoint)) := by
  simp only [gain,sub_self,mul_zero,zero_mul,add_zero,penalty,div_eq_zero_iff,
    mul_eq_zero] at e
  rcases e with (i|j)|j
  · exact Or.inl (s.comm_d i)
  · rw [s.gap5] at j
    exact Or.inr (s.dual_comm_gap (by linarith))
  · norm_num at j

def Twin (A B : Sq ι) (N E : Sq κ) (p q : ℝ) :=
  Balanced (dualA A B p) (dualB A B p) (pick (32/p)) ∧
  Balanced (dualA N E q) (dualB N E q) (pick (32/q))

theorem Joint.twin_mid (u : Joint A B N E r) (s : Side A B (sqrt 32))
    (t : Side N E (sqrt 32))
    (e : Commute (dualA A B (sqrt 32)) (dualB A B (sqrt 32)))
    (f : r = h (midpoint * midpoint)) : Twin A B N E (sqrt 32) (sqrt 32) := by
  unfold Twin
  rw [mid_div]
  have i : midpoint < 1 := by linarith [middle.quarter]
  have m : h midpoint = 32/sqrt 32 := midpoint_root.trans mid_div.symm
  exact (u.dual s t).tight s.dual t.dual (.inl e) middle.pos i middle.pos i m m
    ((mid_joint r).trans f)

theorem Joint.of_twin_mid (u : Joint A B N E r) (s : Side A B (sqrt 32))
    (t : Side N E (sqrt 32)) (e : Twin A B N E (sqrt 32) (sqrt 32)) :
    r = h (midpoint * midpoint) := by
  unfold Twin at e
  rw [mid_div] at e
  exact (mid_joint r).symm.trans ((u.dual s t).of_shapes s.dual t.dual e.1 e.2)

end FormalResearch.Quantum.Renyi.Lower.Six
