import FormalResearch.Quantum.SevenCurve

/-!
# A homogeneous interface for the seventh-order estimates

Package just the hypotheses on A,B used in the direct bound.
The normalized dual below satisfies them without needing a
surjectivity theorem for the CQ normalizer.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def price (P Q : Sq ι) := 64*k 7 (cq P Q)

def mass (A B : Sq ι) := ((A+B)^7).trace.re + ((A-B)^7).trace.re

structure Side (A B : Sq ι) (p : ℝ) : Prop where
  a : A.IsHermitian
  b : B.IsHermitian
  plus : (A+B).PosSemidef
  minus : (A-B).PosSemidef
  norm : (A^7).trace.re = 1
  priceEq : mass A B = 2*p

def Joint (A B : Sq ι) (N E : Sq κ) (r : ℝ) :=
  mass (A ⊗ₖ N) (B ⊗ₖ E) = 2*r

variable {p q r x y : ℝ}

theorem side (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1) :
    Side (total 7 P Q) (bias 7 P Q) (price P Q) := by
  obtain ⟨a,b,c,d⟩ := coordinate_psd 7 hp hq
  have n := total_norm 7 (by decide) hp hq tp
  refine ⟨a.isHermitian,b,c,d,n,?_⟩
  unfold mass price
  linarith [k_coordinates 7 P Q]

theorem joint (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1) :
    Joint (total 7 P Q) (bias 7 P Q) (total 7 R S) (bias 7 R S)
      (price (xorZero P Q R S) (xorOne P Q R S)) := by
  have z : (xorZero P Q R S).PosSemidef := (hp.kronecker hr).add (hq.kronecker hs)
  have o : (xorOne P Q R S).PosSemidef := (hp.kronecker hs).add (hq.kronecker hr)
  have t : (xorZero P Q R S+xorOne P Q R S).trace = 1 := by
    rw [xor_marginal,trace_kronecker,tp,tr,one_mul]
  have e := (side z o t).priceEq
  obtain ⟨g,f⟩ := coordinates_xor 7 hp hq hr hs
  rwa [g,f] at e

theorem Side.price (s : Side A B p) : p = 1+7*seven A B := by
  have e := s.priceEq
  rw [mass,seventh_expand s.a s.b,s.norm] at e
  linarith

theorem Side.psd (s : Side A B p) : A.PosSemidef := by
  have g : (1/2:ℝ) • ((A+B)+(A-B)) = A := by
    rw [show (A+B)+(A-B) = A+A by abel,← two_smul ℝ A,smul_smul]
    norm_num
  exact g ▸ (s.plus.add s.minus).smul (by norm_num : (0:ℝ) ≤ 1/2)

theorem Side.cone (s : Side A B p) : Cone7 A B := cone_seven s.psd s.b s.plus s.minus

theorem Side.low (s : Side A B p) : 1 ≤ p := by
  rw [s.price]
  linarith [seven_nonneg s.psd s.b]

theorem Side.pos (s : Side A B p) : 0 < p := by linarith [s.low]

theorem Side.tensor_norm (s : Side A B p) (t : Side N E q) :
    ((A ⊗ₖ N)^7).trace.re = 1 := by
  have a : (A^7).trace = 1 := by
    have e := Complex.conj_eq_iff_re.mp ((trace_conjTranspose _).symm.trans
      (congrArg Matrix.trace (s.a.pow 7).eq))
    rw [s.norm,Complex.ofReal_one] at e
    exact e.symm
  have g : (A ⊗ₖ N)^7 = (A^7) ⊗ₖ (N^7) := by
    simp only [pow_succ,pow_zero,Matrix.one_mul,← mul_kronecker_mul]
  rw [g,trace_kronecker,a,one_mul,t.norm]

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] in
theorem hermitian_kron (a : A.IsHermitian) (b : N.IsHermitian) : (A ⊗ₖ N).IsHermitian := by
  rw [IsHermitian,conjTranspose_kronecker,a.eq,b.eq]

theorem Joint.poly (u : Joint A B N E r) (s : Side A B p) (t : Side N E q) :
    r = 1+7*seven (A ⊗ₖ N) (B ⊗ₖ E) := by
  rw [Joint,mass,seventh_expand (hermitian_kron s.a t.a) (hermitian_kron s.b t.b),s.tensor_norm t] at u
  linarith


theorem Joint.swap (u : Joint A B N E r) (s : Side A B p) (t : Side N E q) :
    Joint N E A B r := by
  have e := u.poly s t
  rw [Joint,mass,seventh_expand (hermitian_kron t.a s.a) (hermitian_kron t.b s.b),t.tensor_norm s,
    e,seven_tensor t.a t.b,seven_tensor s.a s.b]
  ring


end FormalResearch.Quantum.Renyi.Lower.Seven

