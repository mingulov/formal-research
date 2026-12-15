import FormalResearch.Quantum.SevenTangent
import FormalResearch.Quantum.SevenPhaseCost

/-!
# Both degenerate faces of the direct bound

At price one, every nonconstant coordinate vanishes. The opposite
face follows from the doubled price transformation.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


theorem Side.vanish (s : Side A B 1) :
    portrait A B = ⟨1,0,0,0,0,0,0,0,0,0⟩ := by
  have a := (weighted_gram s.psd (A*A*B)).1
  have c := (weighted_gram s.psd (A*B*A)).1
  simp only [conjTranspose_mul,s.a.eq,s.b.eq,← Matrix.mul_assoc,
    rotate_baaaaab (A := A) (B := B),rotate_abaaaba (A := A) (B := B)] at a c
  change 0 ≤ sA A B at a
  change 0 ≤ sC A B at c
  have b := s.cone.b
  unfold r₂ at b
  have g : Side A B (h 0) := by simpa [h] using s
  have y := g.tangent (by norm_num)
  have f := y.positive.a
  have i := y.positive.b
  have j := y.positive.e
  have k := y.positive.f
  have l := y.positive.g
  have u := y.b
  have v := y.m
  have p := s.price
  have q := s.phase 0
  simp only [delta,portrait,Seven.gramB,Seven.bend₃,seven] at f i j k l u v p q
  have z : sI A B = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (sI A B)])
  simp only [portrait,Spectrum.mk.injEq,s.norm,z]
  exact ⟨trivial,by linarith,by linarith,by linarith,by linarith,
    by linarith,by linarith,by linarith,by linarith,trivial⟩

variable {p q r x y v k : ℝ}

theorem Joint.blank (u : Joint A B N E r) (s : Side A B 1) (t : Side N E q) : r = 1 := by
  rw [← u.portrait_inner s t,s.vanish]
  simp [Spectrum.inner,portrait,t.norm]

theorem Joint.one (u : Joint A B N E r) (a : Side A B (h 1)) (b : Side N E (h y)) :
    r = h (1*y) := by
  have v := u.dual a b
  have i := a.dual
  rw [show (64:ℝ)/h 1 = 1 by norm_num [h]] at i
  have f := v.blank i b.dual
  rw [one_mul]
  rw [div_eq_iff (mul_pos a.pos b.pos).ne'] at f
  norm_num [h] at f ⊢
  linarith


end FormalResearch.Quantum.Renyi.Lower.Seven

