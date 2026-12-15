import FormalResearch.Quantum.SevenOffset

/-!
# A phase cost that vanishes on the direct curve

The Gram vectors are differences of two-B words, so they vanish
at every commuting pair, not just at the erasure endpoint.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


omit [DecidableEq ι] in
theorem phase_word (ha : A.IsHermitian) (hb : B.IsHermitian) :
    ((A*B*B-B*B*A)ᴴ*A*(B*A*B-B*B*A)).trace.im = sI A B := by
  obtain ⟨_,_,_,_,f,g,_⟩ := seven_real ha hb
  simp only [conjTranspose_sub,conjTranspose_mul,ha.eq,hb.eq,Matrix.sub_mul,
    Matrix.mul_sub,← Matrix.mul_assoc,trace_sub,Complex.sub_im,
    rotate_bbaabab,rotate_bbaabba,rotate_abbabab,rotate_abbabba]
  rw [f,g]
  simp [sI]

theorem Side.phase {p : ℝ} (s : Side A B p) (t : ℝ) :
    let l := delta (portrait A B) t
    2*|sI A B| ≤ l.f+l.g := by
  have p := (weighted_gram s.psd ((A*B*B-B*B*A)+Complex.I • (B*A*B-B*B*A))).1
  have q := (weighted_gram s.psd ((A*B*B-B*B*A)+Complex.I • (-(B*A*B-B*B*A)))).1
  rw [phase_trace s.a,r_four s.a s.b,r_six s.a s.b,phase_word s.a s.b] at p
  rw [phase_trace s.a,conjTranspose_neg,Matrix.neg_mul,Matrix.neg_mul,
    Matrix.mul_neg,neg_neg,Matrix.mul_neg,trace_neg,Complex.neg_im,
    r_four s.a s.b,r_six s.a s.b,phase_word s.a s.b] at q
  simp only [delta,portrait]
  unfold r₄ r₆ at p q
  rcases le_total 0 (sI A B) with e|e
  · rw [abs_of_nonneg e]; linarith
  · rw [abs_of_nonpos e]; linarith


end FormalResearch.Quantum.Renyi.Lower.Seven

