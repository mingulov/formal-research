import FormalResearch.Quantum.SeventhCovariance
import FormalResearch.Quantum.SeventhExpansion

/-!
# An exact residue formula at order seven

The 63 nonconstant words split into nine classes with multiplicity
seven. Two are conjugate rather than necessarily real; the phase
correction is included explicitly in the covariance.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

omit [DecidableEq ι] [DecidableEq κ] in
set_option maxHeartbeats 4500000 in
theorem seven_identity (ha : A.IsHermitian) (hb : B.IsHermitian) (N E : Sq κ) :
    16 * (9*seven (A ⊗ₖ N) (B ⊗ₖ E) - seven A B * seven N E) = sevenGap A B N E := by
  rw [seven_tensor ha hb]
  unfold seven sevenGap sevenResidual spanSeven crossed chiral r₁ r₂ r₃ r₄ r₅ r₆ r₇
  ring

theorem cone_seven_branches (hp : P.PosSemidef) (hq : Q.PosSemidef) :
    Cone7 (total 7 P Q) (bias 7 P Q) := by
  obtain ⟨a,b,c,d⟩ := coordinate_psd 7 hp hq
  exact cone_seven a b c d

theorem k_seven_leading (hp : P.PosSemidef) (hq : Q.PosSemidef) (tr : (P+Q).trace = 1) :
    1/64 ≤ k 7 (cq P Q) := by
  obtain ⟨a,b,_⟩ := coordinate_psd 7 hp hq
  rw [seventh_k hp hq tr]
  linarith [seven_nonneg a b]

def becSeven (x y : ℝ) := (1/64-x)*(1/64-y)/(1-1/64)+1/64

theorem seventh_gap (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1) :
    k 7 (cq (xorZero P Q R S) (xorOne P Q R S)) -
      becSeven (k 7 (cq P Q)) (k 7 (cq R S)) =
    sevenGap (total 7 P Q) (bias 7 P Q) (total 7 R S) (bias 7 R S) / (9216/7) := by
  have z : (xorZero P Q R S).PosSemidef := (hp.kronecker hr).add (hq.kronecker hs)
  have o : (xorOne P Q R S).PosSemidef := (hp.kronecker hs).add (hq.kronecker hr)
  have t : (xorZero P Q R S+xorOne P Q R S).trace = 1 := by
    rw [xor_marginal,trace_kronecker,tp,tr,one_mul]
  obtain ⟨e,f⟩ := coordinates_xor 7 hp hq hr hs
  obtain ⟨a,b,_⟩ := coordinate_psd 7 hp hq
  rw [seventh_k z o t,e,f,seventh_k hp hq tp,seventh_k hr hs tr,
    ← seven_identity a.isHermitian b,becSeven]
  ring

theorem seven_gap_iff (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (hr : R.PosSemidef) (hs : S.PosSemidef) :
    sevenGap (total 7 P Q) (bias 7 P Q) (total 7 R S) (bias 7 R S) = 0 ↔
      ErasureExperiment P Q ∨ ErasureExperiment R S := by
  obtain ⟨a,b,c,d⟩ := coordinate_psd 7 hp hq
  obtain ⟨e,f,g,k⟩ := coordinate_psd 7 hr hs
  constructor
  · intro h
    rcases (cone_seven_branches hp hq).zero_imp (cone_seven_branches hr hs) h with t|t
    · exact Or.inl (to_original (by decide : 0 < 7) hp hq (span_seven_cubic a b c d t))
    · exact Or.inr (to_original (by decide : 0 < 7) hr hs (span_seven_cubic e f g k t))
  rintro (h|h)
  · exact cubic_zero_left a.isHermitian b
      (rescale_cubic (split_cubic (erasure_experiment_iff.mp h)) (exponent 7)) _ _
  · exact cubic_zero_right e.isHermitian f
      (rescale_cubic (split_cubic (erasure_experiment_iff.mp h)) (exponent 7)) _ _

end FormalResearch.Quantum.Renyi
