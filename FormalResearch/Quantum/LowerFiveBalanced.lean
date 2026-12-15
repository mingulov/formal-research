import FormalResearch.Quantum.LowerFiveExact
import FormalResearch.Quantum.LowerBalanced

/-!
# Order-five matrix rigidity

Use the A-weighted Gram square and then recover the contrast
on the support of A. The doubled coordinates also meet these
positivity conditions since their two signs are block Grams.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Five
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {r p d e : ℝ}

theorem square_trace (ha : A.IsHermitian) (hb : B.IsHermitian) (r : ℝ) :
    ((B^2 - r • (A^2))ᴴ*A*(B^2 - r • (A^2))).trace.re =
      z A B-2*r*x A B+r^2*(A^5).trace.re := by
  simp only [pow_succ,pow_zero,Matrix.one_mul,conjTranspose_sub,conjTranspose_mul,
    conjTranspose_smul,star_trivial,ha.eq,hb.eq,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_assoc,trace_sub,trace_smul,
    Complex.sub_re,Complex.smul_re,smul_eq_mul,rotate_bbaaa,rotate_bbabb,z,x]
  ring

theorem balanced_iff (ha : A.PosSemidef) (hb : B.IsHermitian)
    (hp : (A+B).PosSemidef) (hn : (A-B).PosSemidef) :
    Balanced A B r ↔ x A B = y A B ∧ x A B = r*(A^5).trace.re ∧
      z A B = r^2*(A^5).trace.re := by
  have t := square_trace ha.isHermitian hb r
  constructor
  · rintro ⟨ab,h⟩
    have e : x A B = r*(A^5).trace.re := by
      unfold x
      rw [Matrix.mul_assoc (A*A*A) B B,← sq B,h,Matrix.mul_smul,trace_smul,
        Complex.smul_re,smul_eq_mul]
      simp only [pow_succ,pow_zero,Matrix.one_mul,Matrix.mul_assoc]
    have k : x A B = y A B := by
      unfold x y
      rw [Matrix.mul_assoc (A*A) B A,ab.symm.eq,← Matrix.mul_assoc]
    rw [h,sub_self] at t
    simp only [Matrix.mul_zero,trace_zero,Complex.zero_re] at t
    exact ⟨k,e,by linarith [congrArg (fun z => r*z) e]⟩
  · rintro ⟨ab,u₀,w₀⟩
    refine ⟨(xy_order ha hb).2 ab,sub_eq_zero.mp ?_⟩
    let T := B^2-r • (A^2)
    have at₀ : A*T = 0 := (weighted_gram ha _).2 (by rw [t,u₀,w₀]; ring)
    have bt := contrast_kernel hp hn at₀
    have ht : Tᴴ = T := by
      simp only [T,conjTranspose_sub,conjTranspose_smul,star_trivial,conjTranspose_pow,
        ha.isHermitian.eq,hb.eq]
    change T = 0
    apply (gram_nonneg T).2
    rw [ht]
    conv_lhs => arg 1; arg 1; lhs; unfold T
    rw [Matrix.sub_mul,Matrix.smul_mul,sq,sq,Matrix.mul_assoc,bt,Matrix.mul_zero,
      Matrix.mul_assoc,at₀,Matrix.mul_zero,smul_zero,sub_zero,trace_zero,Complex.zero_re]

theorem sym_balanced (ha : A.PosSemidef) (hb : B.IsHermitian)
    (hp : (A+B).PosSemidef) (hn : (A-B).PosSemidef) (hw : 0 < (A^5).trace.re)
    (pr : (A^5).trace.re*p = (A^5).trace.re+5*five A B)
    (di : (A^5).trace.re*d = x A B-y A B) (re : (A^5).trace.re*e = y A B-z A B)
    (hx : h (pick p) = p) :
    Symmetric p d e ↔ Balanced A B (pick p) := by
  have h₀ := congrArg (fun t : ℝ => (A^5).trace.re*t) hx
  unfold h at h₀
  unfold five at pr
  rw [balanced_iff ha hb hp hn,Symmetric]
  constructor
  · rintro ⟨a,b⟩
    rw [a] at di
    rw [b,width] at re
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨a,b,c⟩
    constructor
    · apply mul_left_cancel₀ hw.ne'
      linarith
    · apply mul_left_cancel₀ hw.ne'
      unfold width
      linarith

theorem original_balanced (hp : P.PosSemidef) (hq : Q.PosSemidef) :
    Balanced (total 5 P Q) (bias 5 P Q) r ↔ Balanced (P+Q) (P-Q) r := by
  constructor
  · intro l
    let A := total 5 P Q
    let B := bias 5 P Q
    let M := P+Q
    let D := P-Q
    let R := value (-(exponent 5)) M
    have e : A^5 = M := sandwich_scale (hp.add hq) (by decide)
    have am : Commute M A := e ▸ (Commute.refl A).pow_left 5
    have bm : Commute M B := e ▸ l.1.pow_left 5
    have ra : R*A*R = M := total_recover (hp.add hq) _
    have rb : R*B*R = D := undo (hp.add hq) (hp.isHermitian.sub hq.isHermitian)
      (branches hp hq).1 (branches hp hq).2 _
    have g : Balanced (R*A*R) (R*B*R) r := transport l (am.cfc_real _) (bm.cfc_real _)
    rwa [ra,rb] at g
  · intro l
    exact transport l (value_self _ _) (l.1.cfc_real _)


omit [DecidableEq ι] in
theorem dual_signs {U V : Sq ι} (a : U.IsHermitian) (b : V.IsHermitian)
    (e : U*U = P) (f : V*V = Q) :
    (cq P Q + off U V).PosSemidef ∧ (cq P Q - off U V).PosSemidef := by
  have t (X Y : Sq ι) (k : X.IsHermitian) (l : Y.IsHermitian) :
      (fromBlocks (X*X) (X*Y) (Y*X) (Y*Y)).PosSemidef := by
    have z := posSemidef_conjTranspose_mul_self (fromBlocks X Y (0:Sq ι) (0:Sq ι))
    simpa [fromBlocks_conjTranspose,fromBlocks_multiply,k.eq,l.eq] using z
  constructor
  · simpa [cq,off,fromBlocks_add,e,f] using t U V a b
  · simpa [cq,off,sub_eq_add_neg,fromBlocks_neg,fromBlocks_add,e,f] using t U (-V) a b.neg

end FormalResearch.Quantum.Renyi.Lower.Five
