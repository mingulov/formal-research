import FormalResearch.Quantum.SevenFaces

/-!
# The sharp profile is equivalent to an elementary matrix condition

Extract a commutator and a weighted square. Recover the difference
on the kernel by positivity of the two branches; no inverse is needed.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {p q r x y v k : ℝ}

theorem square_trace (ha : A.IsHermitian) (hb : B.IsHermitian) (r : ℝ) :
    ((A*(B^2 - r • (A^2)))ᴴ*A*(A*(B^2 - r • (A^2)))).trace.re =
      sD A B-2*r*sA A B+r^2*(A^7).trace.re := by
  simp only [pow_succ,pow_zero,Matrix.one_mul,conjTranspose_sub,conjTranspose_mul,
    conjTranspose_smul,star_trivial,ha.eq,hb.eq,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_assoc,trace_sub,trace_smul,
    Complex.sub_re,Complex.smul_re,smul_eq_mul,rotate_bbaaaaa,rotate_bbaaabb,sD,sA]
  ring

theorem Side.balanced (s : Side A B p) (e : Direct A B p) :
    Balanced A B (pick p) := by
  have a := s.on_curve e
  have u := congrArg Spectrum.a a
  have v := congrArg Spectrum.b a
  have w := congrArg Spectrum.c a
  have g := congrArg Spectrum.d a
  simp [portrait,spread,origin] at u v w g
  refine ⟨r_one_commute s.psd s.b ?_,sub_eq_zero.mp ?_⟩
  · rw [r₁,u,v,w]
    ring
  let T := B^2-pick p • (A^2)
  have f : A*(A*T) = 0 := (weighted_gram s.psd _).2 (by
    rw [square_trace s.a s.b,g,u,s.norm]
    ring)
  have at₀ : A*T = 0 := by
    apply trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [conjTranspose_mul,s.a.eq,Matrix.mul_assoc,f,Matrix.mul_zero,trace_zero]
  have bt := contrast_kernel s.plus s.minus at₀
  have ht : Tᴴ = T := by
    simp only [T,conjTranspose_sub,conjTranspose_smul,star_trivial,conjTranspose_pow,
      s.a.eq,s.b.eq]
  change T = 0
  apply (gram_nonneg T).2
  rw [ht]
  conv_lhs => arg 1; arg 1; lhs; unfold T
  rw [Matrix.sub_mul,Matrix.smul_mul,sq,sq,Matrix.mul_assoc,bt,Matrix.mul_zero,
    Matrix.mul_assoc,at₀,Matrix.mul_zero,smul_zero,sub_zero,trace_zero,Complex.zero_re]

theorem Side.direct (s : Side A B p) (e : Balanced A B (pick p)) : Direct A B p := by
  let z := pick p
  have k (X : Sq ι) : X*B*A=X*A*B := by
    rw [Matrix.mul_assoc,e.1.symm.eq,← Matrix.mul_assoc]
  have m (X : Sq ι) : X*B*B = z • (X*A*A) := by
    rw [Matrix.mul_assoc,← sq,e.2,sq,Matrix.mul_smul,← Matrix.mul_assoc]
  have n : (A*A*A*A*A*A*A).trace.re = 1 := by
    simpa only [pow_succ,pow_zero,Matrix.one_mul] using s.norm
  have g : sA A B = z := by
    rw [sA,m,trace_smul,Complex.smul_re,smul_eq_mul,n,mul_one]
  have i : sD A B = z^2 := by
    rw [sD,m,trace_smul,Complex.smul_re,smul_eq_mul]
    simp only [k]
    rw [show (A*A*A*A*A*B*B).trace.re=z from g,sq]
  have j : sH A B = z^3 := by
    rw [sH,m,trace_smul,Complex.smul_re,smul_eq_mul]
    simp only [k]
    rw [show (A*A*A*B*B*B*B).trace.re=z^2 from i]
    ring
  have l : sB A B=sA A B ∧ sC A B=sA A B ∧ sE A B=sD A B ∧
      sF A B=sD A B ∧ sG A B=sD A B := by
    simp only [sA,sB,sC,sD,sE,sF,sG,k,and_self]
  simp only [Direct,delta,portrait,origin,Offset.mk.injEq,l.1,l.2.1,l.2.2.1,
    l.2.2.2.1,l.2.2.2.2,g,i,j,z]
  exact ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩

theorem Side.balanced_iff (s : Side A B p) :
    Direct A B p ↔ Balanced A B (pick p) := ⟨s.balanced,s.direct⟩

theorem original_balanced (hp : P.PosSemidef) (hq : Q.PosSemidef) :
    Balanced (total 7 P Q) (bias 7 P Q) r ↔ Balanced (P+Q) (P-Q) r := by
  constructor
  · intro l
    let A := total 7 P Q
    let B := bias 7 P Q
    let M := P+Q
    let D := P-Q
    let R := value (-(exponent 7)) M
    have e : A^7 = M := sandwich_scale (hp.add hq) (by decide)
    have am : Commute M A := e ▸ (Commute.refl A).pow_left 7
    have bm : Commute M B := e ▸ l.1.pow_left 7
    have ra : R*A*R = M := total_recover (hp.add hq) _
    have rb : R*B*R = D := undo (hp.add hq) (hp.isHermitian.sub hq.isHermitian)
      (branches hp hq).1 (branches hp hq).2 _
    have g : Balanced (R*A*R) (R*B*R) r := transport l (am.cfc_real _) (bm.cfc_real _)
    rwa [ra,rb] at g
  · intro l
    exact transport l (value_self _ _) (l.1.cfc_real _)



end FormalResearch.Quantum.Renyi.Lower.Seven
