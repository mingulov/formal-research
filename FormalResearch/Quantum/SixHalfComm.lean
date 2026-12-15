import FormalResearch.Quantum.SixSector

/-!
# Equality at a vanishing commutator row

The second row is a double commutator. The first is a
commutator with a square. Positivity permits taking a square root.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {p t : ℝ}

theorem Side.comm_d (s : Side A B p) (e : (delta (portrait A B) t).d = 0) :
    Commute A B := by
  have g : cubic B A 0 1 (-2) = 0 := by
    apply (gram_nonneg _).2
    rw [cubic_identity s.b s.a,cubic_swap]
    simp only [delta,reverseGram] at e ⊢
    linarith
  have f := congrArg (fun M : Sq ι => (M*B).trace.re) g
  simp only [cubic,Matrix.add_mul,Matrix.smul_mul,trace_add,trace_smul,
    Complex.add_re,Complex.smul_re,smul_eq_mul,Matrix.zero_mul,trace_zero,Complex.zero_re,
    (rotations A B).1] at f
  apply (first_gap s.a s.b).2
  unfold u v
  linarith

theorem Side.comm_c (s : Side A B p) (e : sixU A B = sixW A B) :
    Commute A B := by
  have a : ((A*A*B-B*A*A)ᴴ*(A*A*B-B*A*A)).trace.re =
      2*(sixU A B-sixW A B) := by
    simp only [conjTranspose_sub,conjTranspose_mul,s.a.eq,s.b.eq,Matrix.sub_mul,
      Matrix.mul_sub,← Matrix.mul_assoc,trace_sub,Complex.sub_re,
      rotate_baaaab,rotate_baabaa,rotate_aabbaa,sixU,sixW]
    ring
  have g : Commute (A^2) B := by
    rw [sq]
    exact (sub_eq_zero.mp ((gram_nonneg _).2 (a.trans (by rw [e]; ring)))).trans
      (Matrix.mul_assoc B A A)
  have f : 0 ≤ A := by
    have j := ((s.plus.add s.minus).smul (by norm_num : (0:ℝ) ≤ 1/2)).nonneg
    rwa [show (1/2:ℝ) • (A+B+(A-B)) = A by module] at j
  have u : Commute (CFC.sqrt (A^2)) B := by
    rw [CFC.sqrt_eq_rpow,CFC.rpow_eq_cfc_real ((Matrix.nonneg_iff_posSemidef.mp f).pow 2).nonneg]
    exact g.cfc_real _
  rwa [CFC.sqrt_sq A f] at u

theorem Side.dual_comm_gap (s : Side A B p) (e : g₅ A B = 0) :
    Commute (dualA A B p) (dualB A B p) := by
  apply s.dual.comm_c
  change (portrait _ _).u = (portrait _ _).w
  rw [s.normalized_walsh]
  simp only [Spectrum.dilate,Spectrum.walsh,portrait]
  unfold g₅ at e
  linarith only [congrArg (fun x => 1/p*x) e]

theorem Side.balanced_b (s : Side A B (h t)) (a : 0 < t)
    (e : (delta (portrait A B) t).b = 0) : Balanced A B t := by
  have g := odd_identity s.a s.b t
  obtain ⟨i,j⟩ := errors_nn s.a s.b
  have q : sixQ A B = t^3 := sub_eq_zero.mp e
  have v := s.price
  rw [h,aggregate,q] at v
  have f : fourth A B = t^2+t-second A B := by linarith
  apply balanced_of_tight s.a s.b s.plus s.minus s.norm a s.price _ q
  apply le_antisymm (envelope s.a s.b s.norm a.le s.price).1
  apply le_of_mul_le_mul_left _ (show 0 < 2*t+t^2 by positivity)
  rw [q,f] at g
  linarith only [g,(gram_nonneg (oddCubic A B t)).1,
    mul_nonneg (show 0 ≤ 3*t by positivity) j, mul_nonneg (sq_nonneg t) i]

end FormalResearch.Quantum.Renyi.Lower.Six
