import FormalResearch.Quantum.QuarticMoments

/-!
# An exact nonnegative remainder for the order-four erasure bound

The three real trace moments multiply individually. The discrepancy
from the BEC formula is their weighted covariance. Keeping the middle
summand gives strictness as soon as both inputs are non-flat.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

section
omit [DecidableEq ι] [DecidableEq κ]

theorem real_moments (ha : A.IsHermitian) (hb : B.IsHermitian) :
    (A*A*B*B).trace = (u A B : ℂ) ∧ (A*B*A*B).trace = (v A B : ℂ) ∧
    (B*B*B*B).trace = (w B : ℂ) := by
  have real (Z : Sq ι) (h : Zᴴ.trace = Z.trace) : Z.trace = (Z.trace.re : ℂ) :=
    (Complex.conj_eq_iff_re.mp ((trace_conjTranspose Z).symm.trans h)).symm
  obtain ⟨_,b,_,d⟩ := rotations A B
  refine ⟨real _ ?_,real _ ?_,real _ ?_⟩ <;>
    simp only [conjTranspose_mul,ha.eq,hb.eq,← Matrix.mul_assoc,b,d]

theorem moment_tensor (ha : A.IsHermitian) (hb : B.IsHermitian) (N E : Sq κ) :
    moment (A ⊗ₖ N) (B ⊗ₖ E) =
      4*u A B*u N E + 2*v A B*v N E + w B*w E := by
  obtain ⟨a,b,c⟩ := real_moments ha hb
  simp only [moment,u,v,w,← mul_kronecker_mul,trace_kronecker]
  rw [a,b,c]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,u,v,w,mul_assoc]

def gap (A B : Sq ι) (N E : Sq κ) :=
  8*(u A B-v A B)*(u N E-v N E) +
  4*(u A B-w B)*(u N E-w E) +
  2*(v A B-w B)*(v N E-w E)

theorem moment_identity (ha : A.IsHermitian) (hb : B.IsHermitian) (N E : Sq κ) :
    7*moment (A ⊗ₖ N) (B ⊗ₖ E) - moment A B * moment N E = gap A B N E := by
  rw [moment_tensor ha hb]
  unfold moment gap
  ring

structure Sorted (A B : Sq ι) : Prop where
  uv : v A B ≤ u A B
  vw : w B ≤ v A B
  nn : 0 ≤ w B

theorem Sorted.nonneg (s : Sorted A B) : 0 ≤ moment A B := by
  unfold moment
  linarith [s.uv,s.vw,s.nn]

theorem Sorted.gap_lower (s : Sorted A B) (t : Sorted N E) :
    4*(u A B-w B)*(u N E-w E) ≤ gap A B N E := by
  have a := mul_nonneg (sub_nonneg.mpr s.uv) (sub_nonneg.mpr t.uv)
  have b := mul_nonneg (sub_nonneg.mpr s.vw) (sub_nonneg.mpr t.vw)
  unfold gap
  linarith

theorem Sorted.gap_nonnegative (s : Sorted A B) (t : Sorted N E) : 0 ≤ gap A B N E :=
  le_trans (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (s.vw.trans s.uv)))
    (sub_nonneg.mpr (t.vw.trans t.uv))) (s.gap_lower t)

def Flat (A B : Sq ι) := u A B = w B

theorem Sorted.gap_zero (s : Sorted A B) (t : Sorted N E) :
    gap A B N E = 0 ↔ Flat A B ∨ Flat N E := by
  constructor
  · intro h
    by_contra! ne
    have a := lt_of_le_of_ne (s.vw.trans s.uv) (Ne.symm ne.1)
    have b := lt_of_le_of_ne (t.vw.trans t.uv) (Ne.symm ne.2)
    exact (lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) (sub_pos.mpr a))
      (sub_pos.mpr b)) (s.gap_lower t)).ne' h
  rintro (a|a)
  · have e := le_antisymm s.uv (a ▸ s.vw)
    simp [gap,e,show u A B = w B from a]
  · have e := le_antisymm t.uv (a ▸ t.vw)
    simp [gap,e,show u N E = w E from a]

end

theorem sorted_four (hp : P.PosSemidef) (hq : Q.PosSemidef) :
    Sorted (total 4 P Q) (bias 4 P Q) := by
  obtain ⟨a,b,c,d⟩ := coordinate_psd 4 hp hq
  exact ⟨(first_gap a.isHermitian b).1,(second_gap c d b).1,last_nonneg b⟩

theorem k_four_leading (hp : P.PosSemidef) (hq : Q.PosSemidef) (tr : (P+Q).trace = 1) :
    1/8 ≤ k 4 (cq P Q) := by
  rw [fourth_k hp hq tr]
  linarith [(sorted_four hp hq).nonneg]

def becFour (x y : ℝ) := (1/8-x)*(1/8-y)/(1-1/8)+1/8

theorem quartic_gap (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1) :
    k 4 (cq (xorZero P Q R S) (xorOne P Q R S)) -
      becFour (k 4 (cq P Q)) (k 4 (cq R S)) =
    gap (total 4 P Q) (bias 4 P Q) (total 4 R S) (bias 4 R S) / 56 := by
  have z : (xorZero P Q R S).PosSemidef := (hp.kronecker hr).add (hq.kronecker hs)
  have o : (xorOne P Q R S).PosSemidef := (hp.kronecker hs).add (hq.kronecker hr)
  have t : (xorZero P Q R S+xorOne P Q R S).trace = 1 := by
    rw [xor_marginal,trace_kronecker,tp,tr,one_mul]
  obtain ⟨e,f⟩ := coordinates_xor 4 hp hq hr hs
  obtain ⟨a,b,_⟩ := coordinate_psd 4 hp hq
  rw [fourth_k z o t,e,f,fourth_k hp hq tp,fourth_k hr hs tr,
    ← moment_identity a.isHermitian b,becFour]
  ring

end FormalResearch.Quantum.Renyi
