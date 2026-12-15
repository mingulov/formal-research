import FormalResearch.Quantum.LowerSixRect

/-!
# The block dual transforms the XOR price at every integer power

Multiply rectangular factors before taking the trace. The two
orthogonal ranges recover the sum and difference channels of the
original product. The identities hold even at zero eigenvalues.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def diagDual (A B : Sq ι) := cq (A+B) (A-B)
def biasDual (A B : Sq ι) := off (CFC.sqrt (A+B)) (CFC.sqrt (A-B))

section
omit [DecidableEq ι] [DecidableEq κ]

theorem tensor_orth (X Y : Matrix (ι ⊕ ι) ι ℂ) (L M : Matrix (κ ⊕ κ) κ ℂ)
    (a : Xᴴ*Y = 0) (b : Yᴴ*X = 0) (e : Lᴴ*M = 0) (f : Mᴴ*L = 0) :
    (X ⊗ₖ L + Y ⊗ₖ M)ᴴ * (X ⊗ₖ M + Y ⊗ₖ L) = 0 := by
  simp only [conjTranspose_add,conjTranspose_kronecker,Matrix.add_mul,Matrix.mul_add,
    ← mul_kronecker_mul,a,b,e,f,kronecker_zero,zero_kronecker,zero_add]

theorem tensor_inner (X Y : Matrix (ι ⊕ ι) ι ℂ) (L M : Matrix (κ ⊕ κ) κ ℂ)
    (a : Xᴴ*Y = 0) (b : Yᴴ*X = 0) :
    (X ⊗ₖ L + Y ⊗ₖ M)ᴴ * (X ⊗ₖ L + Y ⊗ₖ M) =
      (Xᴴ*X) ⊗ₖ (Lᴴ*L) + (Yᴴ*Y) ⊗ₖ (Mᴴ*M) := by
  simp only [conjTranspose_add,conjTranspose_kronecker,Matrix.add_mul,Matrix.mul_add,
    ← mul_kronecker_mul,a,b,zero_kronecker,zero_add,add_zero]

theorem tensor_outer (X Y : Matrix (ι ⊕ ι) ι ℂ) (L M : Matrix (κ ⊕ κ) κ ℂ) :
    (X ⊗ₖ L + Y ⊗ₖ M) * (X ⊗ₖ L + Y ⊗ₖ M)ᴴ +
      (X ⊗ₖ M + Y ⊗ₖ L) * (X ⊗ₖ M + Y ⊗ₖ L)ᴴ =
      (X*Xᴴ+Y*Yᴴ) ⊗ₖ (L*Lᴴ+M*Mᴴ) + (X*Yᴴ+Y*Xᴴ) ⊗ₖ (L*Mᴴ+M*Lᴴ) := by
  simp only [conjTranspose_add,conjTranspose_kronecker,Matrix.add_mul,Matrix.mul_add,
    ← mul_kronecker_mul,add_kronecker,kronecker_add]
  abel

omit [Fintype ι] [Fintype κ] in
theorem signs (A B : Sq ι) (N E : Sq κ) :
    (A+B) ⊗ₖ (N+E) + (A-B) ⊗ₖ (N-E) = (2:ℝ) • (A ⊗ₖ N + B ⊗ₖ E) ∧
    (A+B) ⊗ₖ (N-E) + (A-B) ⊗ₖ (N+E) = (2:ℝ) • (A ⊗ₖ N - B ⊗ₖ E) := by
  constructor <;> ext x y <;> simp only [two_smul,Matrix.add_apply,Matrix.sub_apply,kroneckerMap_apply] <;> ring

end

theorem dual_product {U V : Sq ι} {W T : Sq κ} (u : U.IsHermitian) (v : V.IsHermitian)
    (w : W.IsHermitian) (t : T.IsHermitian)
    (a : U*U = A+B) (b : V*V = A-B) (c : W*W = N+E) (d : T*T = N-E)
    {m : ℕ} (hm : 0 < m) :
    ((diagDual A B ⊗ₖ diagDual N E + off U V ⊗ₖ off W T)^m).trace.re =
      (2:ℝ)^m * (((A ⊗ₖ N + B ⊗ₖ E)^m).trace.re + ((A ⊗ₖ N - B ⊗ₖ E)^m).trace.re) := by
  have r := rows_right u v
  have s := rows_right w t
  rw [a,b] at r
  rw [c,d] at s
  have z := (rows_left U V).2.2.1
  have k := (rows_left V U).2.2.2
  have l := (rows_left W T).2.2.1
  have n := (rows_left T W).2.2.2
  have e := orth_trace _ _ (tensor_orth _ _ _ _ z k l n) hm
  rw [tensor_outer,r.1,r.2,s.1,s.2,tensor_inner _ _ _ _ z k,tensor_inner _ _ _ _ z k,
    (rows_left U U).1,(rows_left V V).2.1,(rows_left W W).1,(rows_left T T).2.1,
    u.eq,v.eq,w.eq,t.eq,a,b,c,d,(signs A B N E).1,(signs A B N E).2,
    smul_pow,smul_pow,trace_smul,trace_smul] at e
  rw [diagDual,diagDual,e,Complex.add_re,Complex.smul_re,Complex.smul_re,mul_add]
  rfl


omit [DecidableEq ι] in
theorem off_flip (U V : Sq ι) : off U (-V) = -off U V := by
  simp [off,fromBlocks_neg]

theorem dual_one {U V : Sq ι} (u : U.IsHermitian) (v : V.IsHermitian)
    (a : U*U = A+B) (b : V*V = A-B) {m : ℕ} (hm : 0 < m) :
    ((diagDual A B + off U V)^m).trace.re = (2:ℝ)^m * (A^m).trace.re := by
  have r := rows_right u v
  rw [a,b] at r
  have e := gram_trace (top U + bot V) hm
  have l : (top U + bot V) * (top U + bot V)ᴴ = diagDual A B + off U V := by
    rw [diagDual,← r.1,← r.2,conjTranspose_add,Matrix.add_mul,Matrix.mul_add,
      Matrix.mul_add]
    abel
  have g : (top U + bot V)ᴴ * (top U + bot V) = (2:ℝ) • A := by
    rw [conjTranspose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,(rows_left U U).1,
      (rows_left U V).2.2.1,(rows_left V U).2.2.2,(rows_left V V).2.1,
      u.eq,v.eq,a,b,two_smul]
    abel
  rw [l,g,smul_pow,trace_smul] at e
  rw [e,Complex.smul_re]
  rfl

theorem dual_sign_prices {U V : Sq ι} (u : U.IsHermitian) (v : V.IsHermitian)
    (a : U*U = A+B) (b : V*V = A-B) {m : ℕ} (hm : 0 < m) :
    ((diagDual A B + off U V)^m).trace.re + ((diagDual A B - off U V)^m).trace.re =
      2*(2:ℝ)^m * (A^m).trace.re := by
  have f := dual_one u v.neg a (show (-V)*(-V) = A-B by simp [b]) hm
  rw [off_flip,← sub_eq_add_neg] at f
  rw [f,dual_one u v a b hm]
  ring

theorem dual_tensor_prices {U V : Sq ι} {W T : Sq κ} (u : U.IsHermitian) (v : V.IsHermitian)
    (w : W.IsHermitian) (t : T.IsHermitian)
    (a : U*U = A+B) (b : V*V = A-B) (c : W*W = N+E) (d : T*T = N-E)
    {m : ℕ} (hm : 0 < m) :
    ((diagDual A B ⊗ₖ diagDual N E + off U V ⊗ₖ off W T)^m).trace.re +
      ((diagDual A B ⊗ₖ diagDual N E - off U V ⊗ₖ off W T)^m).trace.re =
      2*(2:ℝ)^m * (((A ⊗ₖ N + B ⊗ₖ E)^m).trace.re + ((A ⊗ₖ N - B ⊗ₖ E)^m).trace.re) := by
  have f := dual_product u v.neg w t a (show (-V)*(-V) = A-B by simp [b]) c d hm
  have e : (-off U V) ⊗ₖ off W T = -(off U V ⊗ₖ off W T) := by
    ext x y
    simp [kroneckerMap_apply]
  rw [off_flip,e,← sub_eq_add_neg] at f
  rw [f,dual_product u v w t a b c d hm]
  ring


end FormalResearch.Quantum.Renyi.Lower.Six
