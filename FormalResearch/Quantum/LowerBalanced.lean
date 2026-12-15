import FormalResearch.Quantum.LowerExact

/-!
# Matrix tests for the two equality families

Saturation of the symmetric profile means the contrast commutes
with the total and its square is proportional to the total square.
This characterization is homogeneous and also applies to the dual.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def Balanced (A B : Sq ι) (x : ℝ) := Commute A B ∧ B^2 = x • (A^2)

variable {x p d e : ℝ}

theorem square_trace (ha : A.IsHermitian) (hb : B.IsHermitian) (x : ℝ) :
    ((B^2 - x • (A^2))ᴴ*(B^2 - x • (A^2))).trace.re =
      w B-2*x*u A B+x^2*w A := by
  obtain ⟨_,b,_,_⟩ := rotations A B
  simp only [sq,conjTranspose_sub,conjTranspose_mul,conjTranspose_smul,star_trivial,
    ha.eq,hb.eq,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    ← Matrix.mul_assoc,trace_sub,trace_smul,Complex.sub_re,Complex.smul_re,
    smul_eq_mul,b,w,u]
  ring

theorem balanced_iff (ha : A.IsHermitian) (hb : B.IsHermitian) :
    Balanced A B x ↔ u A B = v A B ∧ u A B = x*w A ∧ w B = x^2*w A := by
  have t := square_trace ha hb x
  constructor
  · rintro ⟨ab,h⟩
    have e : u A B = x*w A := by
      unfold u w
      rw [Matrix.mul_assoc (A*A) B B,← sq B,h,Matrix.mul_smul,trace_smul,
        Complex.smul_re,smul_eq_mul,sq,← Matrix.mul_assoc]
    have k : u A B = v A B := by
      unfold u v
      rw [Matrix.mul_assoc A B A,ab.symm.eq,← Matrix.mul_assoc]
    rw [h,sub_self] at t
    simp only [Matrix.mul_zero,trace_zero,Complex.zero_re] at t
    exact ⟨k,e,by linarith [congrArg (fun z => x*z) e]⟩
  · rintro ⟨ab,u₀,w₀⟩
    refine ⟨(first_gap ha hb).2 ab,sub_eq_zero.mp ((gram_nonneg _).2 ?_)⟩
    rw [t,u₀,w₀]
    ring

theorem sym_balanced (ha : A.IsHermitian) (hb : B.IsHermitian) (hw : 0 < w A)
    (pr : w A*p = w A+moment A B) (di : w A*d = u A B-v A B)
    (re : w A*e = v A B-w B) (hx : h (pick p) = p) :
    Symmetric p d e ↔ Balanced A B (pick p) := by
  have h₀ := congrArg (fun z : ℝ => w A*z) hx
  unfold h at h₀
  unfold moment at pr
  rw [balanced_iff ha hb,Symmetric]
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

theorem transport {U : Sq ι} (h : Balanced A B x)
    (l : Commute U A) (r : Commute U B) :
    Balanced (U*A*U) (U*B*U) x := by
  have e : U*A*U = U^2*A := by rw [Matrix.mul_assoc,l.symm.eq,← Matrix.mul_assoc,sq]
  have f : U*B*U = U^2*B := by rw [Matrix.mul_assoc,r.symm.eq,← Matrix.mul_assoc,sq]
  rw [e,f]
  have a := l.pow_left 2
  have b := r.pow_left 2
  refine ⟨((Commute.refl _).mul_left a.symm).mul_right (b.mul_left h.1),?_⟩
  rw [a.mul_pow,b.mul_pow,h.2,Matrix.mul_smul]

theorem original_balanced (hp : P.PosSemidef) (hq : Q.PosSemidef) :
    Balanced (total 4 P Q) (bias 4 P Q) x ↔ Balanced (P+Q) (P-Q) x := by
  constructor
  · intro l
    let A := total 4 P Q
    let B := bias 4 P Q
    let M := P+Q
    let D := P-Q
    let R := value (-(exponent 4)) M
    have e : A^4 = M := sandwich_scale (hp.add hq) (by decide)
    have am : Commute M A := e ▸ (Commute.refl A).pow_left 4
    have bm : Commute M B := e ▸ l.1.pow_left 4
    have ra : R*A*R = M := total_recover (hp.add hq) _
    have rb : R*B*R = D := undo (hp.add hq) (hp.isHermitian.sub hq.isHermitian)
      (branches hp hq).1 (branches hp hq).2 _
    have g : Balanced (R*A*R) (R*B*R) x := transport l (am.cfc_real _) (bm.cfc_real _)
    rwa [ra,rb] at g
  · intro l
    exact transport l (value_self _ _) (l.1.cfc_real _)

end FormalResearch.Quantum.Renyi.Lower
