import FormalResearch.Quantum.FifthMoments

/-!
# Order-five positivity without assuming commutation

For X = AB−BA, the first gap is Tr X*AX. For the second,
combine the two Gram traces of B²∓BA against A±B. These
identities also retain equality information on a singular support.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

theorem weighted_gram (ha : A.PosSemidef) (X : Sq ι) :
    0 ≤ (Xᴴ*A*X).trace.re ∧ ((Xᴴ*A*X).trace.re = 0 → A*X = 0) := by
  obtain ⟨U,rfl⟩ := psd_factor ha
  obtain ⟨a,b⟩ := gram_nonneg (U*X)
  have e : Xᴴ*(Uᴴ*U)*X = (U*X)ᴴ*(U*X) := by
    simp only [conjTranspose_mul,Matrix.mul_assoc]
  rw [e]
  exact ⟨a,fun z => by rw [Matrix.mul_assoc,b z,Matrix.mul_zero]⟩

omit [DecidableEq ι] in
theorem xy_gap (ha : A.IsHermitian) (hb : B.IsHermitian) :
    ((A*B-B*A)ᴴ*A*(A*B-B*A)).trace.re = x A B-y A B := by
  simp only [conjTranspose_sub,conjTranspose_mul,ha.eq,hb.eq,Matrix.sub_mul,
    Matrix.mul_sub,← Matrix.mul_assoc,trace_sub,Complex.sub_re,
    rotate_baaab,rotate_baaba,rotate_abaab,rotate_ababa,x,y]
  ring

omit [DecidableEq ι] in
set_option maxHeartbeats 800000 in
theorem yz_gap (ha : A.IsHermitian) (hb : B.IsHermitian) :
    ((B*B-B*A)ᴴ*(A+B)*(B*B-B*A)).trace.re +
      ((B*B+B*A)ᴴ*(A-B)*(B*B+B*A)).trace.re = 2*(y A B-z A B) := by
  simp only [conjTranspose_sub,conjTranspose_add,conjTranspose_mul,ha.eq,hb.eq,
    Matrix.sub_mul,Matrix.add_mul,Matrix.mul_sub,Matrix.mul_add,← Matrix.mul_assoc,
    trace_sub,trace_add,Complex.sub_re,Complex.add_re,
    rotate_ababa,rotate_bbabb,rotate_bbbba,y,z]
  ring

theorem xy_order (ha : A.PosSemidef) (hb : B.IsHermitian) :
    y A B ≤ x A B ∧ (x A B = y A B → A*B = B*A) := by
  obtain ⟨p,q⟩ := weighted_gram ha (A*B-B*A)
  rw [xy_gap ha.isHermitian hb] at p q
  refine ⟨sub_nonneg.mp p,fun h => ?_⟩
  let X := A*B-B*A
  have e : A*X = 0 := q (sub_eq_zero.mpr h)
  have k : Xᴴ = -X := by simp [X,ha.isHermitian.eq,hb.eq]
  have rev := congrArg Matrix.conjTranspose e
  rw [conjTranspose_mul,k,ha.isHermitian.eq,Matrix.neg_mul,conjTranspose_zero,neg_eq_zero] at rev
  have small : (Xᴴ*X).trace = 0 := by
    rw [k,Matrix.neg_mul,trace_neg,neg_eq_zero]
    conv_lhs => arg 1; lhs; unfold X
    rw [Matrix.sub_mul,trace_sub,trace_mul_cycle,rev,Matrix.zero_mul,Matrix.mul_assoc,
      e,Matrix.mul_zero,trace_zero,sub_zero]
  exact sub_eq_zero.mp (trace_conjTranspose_mul_self_eq_zero_iff.mp small)

theorem yz_order (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hp : (A+B).PosSemidef) (hn : (A-B).PosSemidef) :
    z A B ≤ y A B ∧ (y A B = z A B → (A+B)*B*(A-B) = 0) := by
  obtain ⟨p,q⟩ := weighted_gram hp (B*B-B*A)
  have n := (weighted_gram hn (B*B+B*A)).1
  have e := yz_gap ha hb
  refine ⟨by linarith,fun h => ?_⟩
  have d := q (by linarith)
  rw [Matrix.mul_assoc,← neg_sub B A,Matrix.mul_neg,Matrix.mul_sub,Matrix.mul_neg,neg_eq_zero]
  exact d

theorem z_nonneg (ha : A.PosSemidef) (hb : B.IsHermitian) :
    0 ≤ z A B := by
  have e := (weighted_gram ha (B*B)).1
  simpa only [conjTranspose_mul,hb.eq,← Matrix.mul_assoc,rotate_bbabb,z] using e

end FormalResearch.Quantum.Renyi
