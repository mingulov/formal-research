import FormalResearch.Quantum.SixthCovariance
import FormalResearch.Quantum.SixthMoments

/-!
# An exact residue formula at order six

The 31 nonconstant words carry cyclic multiplicities 6,6,3,6,6,3,1.
After subtracting the erasure expression their weighted covariance
is represented by the entrywise positive matrix in SixthCovariance.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

omit [DecidableEq ι] [DecidableEq κ] in
set_option maxHeartbeats 4500000 in
theorem six_identity (ha : A.IsHermitian) (hb : B.IsHermitian) (N E : Sq κ) :
    25 * (31*six (A ⊗ₖ N) (B ⊗ₖ E) - six A B * six N E) = sixGap A B N E := by
  rw [six_tensor ha hb]
  unfold six sixGap sixResidual spanSix g₁ g₂ g₃ g₄ g₅ g₆
  ring

theorem cone_six (hp : P.PosSemidef) (hq : Q.PosSemidef) :
    Cone (total 6 P Q) (bias 6 P Q) := by
  obtain ⟨a,b,c,d⟩ := coordinate_psd 6 hp hq
  exact cone_of_psd a.isHermitian b c d

theorem k_six_leading (hp : P.PosSemidef) (hq : Q.PosSemidef) (tr : (P+Q).trace = 1) :
    1/32 ≤ k 6 (cq P Q) := by
  obtain ⟨a,b,_⟩ := coordinate_psd 6 hp hq
  rw [sixth_k hp hq tr]
  linarith [(cone_six hp hq).nonneg a.isHermitian b]

def becSix (x y : ℝ) := (1/32-x)*(1/32-y)/(1-1/32)+1/32

theorem sixth_gap (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1) :
    k 6 (cq (xorZero P Q R S) (xorOne P Q R S)) -
      becSix (k 6 (cq P Q)) (k 6 (cq R S)) =
    sixGap (total 6 P Q) (bias 6 P Q) (total 6 R S) (bias 6 R S) / 24800 := by
  have z : (xorZero P Q R S).PosSemidef := (hp.kronecker hr).add (hq.kronecker hs)
  have o : (xorOne P Q R S).PosSemidef := (hp.kronecker hs).add (hq.kronecker hr)
  have t : (xorZero P Q R S+xorOne P Q R S).trace = 1 := by
    rw [xor_marginal,trace_kronecker,tp,tr,one_mul]
  obtain ⟨e,f⟩ := coordinates_xor 6 hp hq hr hs
  obtain ⟨a,b,_⟩ := coordinate_psd 6 hp hq
  rw [sixth_k z o t,e,f,sixth_k hp hq tp,sixth_k hr hs tr,
    ← six_identity a.isHermitian b,becSix]
  ring

end FormalResearch.Quantum.Renyi
