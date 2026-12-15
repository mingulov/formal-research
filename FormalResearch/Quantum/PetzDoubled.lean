import FormalResearch.Quantum.PetzAlign

/-!
# An exact cubic test for doubled commutation

The off-diagonal intertwiner contains one square root on each side.
Alignment survives these roots; conversely, multiplying by them
recovers the original polynomial identity. No inverses are used.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

variable {m : ℕ} {r s H G : ℝ}


theorem root_two (p : P.PosSemidef) : root 2 P = CFC.sqrt P := by
  have g : (CFC.sqrt P).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have f := power_root g (show 0 < (2:ℕ) by decide)
  rw [sq,CFC.sqrt_mul_sqrt_self _ p.nonneg] at f
  exact f

theorem Aligned.cross (h : Aligned P Q) (p : P.PosSemidef) (q : Q.PosSemidef) :
    P*(CFC.sqrt P*CFC.sqrt Q) = CFC.sqrt P*CFC.sqrt Q*Q := by
  have a : Aligned (CFC.sqrt P) (CFC.sqrt Q) := by
    rw [← root_two p,← root_two q]
    exact h.roots p q (by decide)
  have e : SemiconjBy (CFC.sqrt P*CFC.sqrt Q) (CFC.sqrt Q) (CFC.sqrt P) :=
    (show CFC.sqrt P*(CFC.sqrt P*CFC.sqrt Q) = _ from a).symm
  have g := (e.pow_right 2).eq.symm
  rw [sq,sq,CFC.sqrt_mul_sqrt_self _ p.nonneg,CFC.sqrt_mul_sqrt_self _ q.nonneg] at g
  exact g

theorem aligned_of_cross (p : P.PosSemidef) (q : Q.PosSemidef)
    (e : P*(CFC.sqrt P*CFC.sqrt Q) = CFC.sqrt P*CFC.sqrt Q*Q) : Aligned P Q := by
  let U := CFC.sqrt P
  let V := CFC.sqrt Q
  have a : U*U=P := CFC.sqrt_mul_sqrt_self _ p.nonneg
  have b : V*V=Q := CFC.sqrt_mul_sqrt_self _ q.nonneg
  have i : P*U=U*P := by rw [← a,Matrix.mul_assoc]
  have j : Q*V=V*Q := by rw [← b,Matrix.mul_assoc]
  have h : P*(U*V) = U*V*Q := e
  have k : P*Q = U*(U*V)*V := by rw [← Matrix.mul_assoc,a,Matrix.mul_assoc,b]
  rw [Aligned,k,← Matrix.mul_assoc,← Matrix.mul_assoc,i,Matrix.mul_assoc _ _ (U*V),h,
    Matrix.mul_assoc,Matrix.mul_assoc (U*(U*V)),← j]
  simp only [Matrix.mul_assoc]

theorem doubled_iff_aligned (p : P.PosSemidef) (q : Q.PosSemidef) :
    Commute (cq P Q) (off (CFC.sqrt P) (CFC.sqrt Q)) ↔ Aligned P Q := by
  constructor
  · intro h
    apply aligned_of_cross p q
    ext i j
    have e := congrArg (fun Z => Z (Sum.inl i) (Sum.inr j)) h.eq
    simpa [cq,off,fromBlocks_multiply] using e
  · intro h
    have i := h.cross p q
    have j := (h.symm p.isHermitian q.isHermitian).cross q p
    simp [Commute,SemiconjBy,cq,off,fromBlocks_multiply,i,j]

end FormalResearch.Quantum.Renyi.Petz
