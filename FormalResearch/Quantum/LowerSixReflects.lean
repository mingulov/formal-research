import FormalResearch.Quantum.LowerSixPure
import FormalResearch.Quantum.LowerSixBlock

/-!
# Pure inputs are commuting in the doubled picture

The lemma actually covers any two normalized branch operators
that are multiples of projections with a common scale. This is
strictly broader than a pair of rank-one states.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def Reflects (P Q : Sq ι) :=
  let A := total 6 P Q
  let B := bias 6 P Q
  Commute (diagDual A B) (biasDual A B)

omit [DecidableEq ι] in
theorem sqrt_scale {U : Sq ι} {c : ℂ} (ha : A.IsHermitian) (hu : U.IsHermitian)
    (e : U*U = A) (f : A*A = c • A) : A*U = c • U ∧ U*A = c • U := by
  let T := A*U-c • U
  have z : T*U = 0 := by
    unfold T
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc,e,f,sub_self]
  have r : T*Tᴴ = 0 := by
    conv_lhs => rhs; unfold T
    rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_smul,hu.eq,ha.eq,
      Matrix.mul_sub,Matrix.mul_smul,← Matrix.mul_assoc,z,Matrix.zero_mul,smul_zero,sub_zero]
  have g : Tᴴ = 0 := by
    apply (gram_nonneg _).2
    rw [conjTranspose_conjTranspose,r,trace_zero,Complex.zero_re]
  have h : A*U = c • U := sub_eq_zero.mp (by simpa using congrArg (fun Z => Zᴴ) g : T = 0)
  rw [h,← h,← e,Matrix.mul_assoc]
  exact ⟨rfl,rfl⟩

theorem reflects_of_scale {c : ℂ} (hp : (A+B).PosSemidef) (hm : (A-B).PosSemidef)
    (p : (A+B)*(A+B) = c • (A+B)) (q : (A-B)*(A-B) = c • (A-B)) :
    Commute (diagDual A B) (biasDual A B) := by
  let U := CFC.sqrt (A+B)
  let V := CFC.sqrt (A-B)
  have a : U.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have b : V.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have g : U*U = A+B := CFC.sqrt_mul_sqrt_self _ hp.nonneg
  have f : V*V = A-B := CFC.sqrt_mul_sqrt_self _ hm.nonneg
  obtain ⟨r,s⟩ := sqrt_scale hp.isHermitian a.isHermitian g p
  obtain ⟨t,u⟩ := sqrt_scale hm.isHermitian b.isHermitian f q
  change Commute (cq (A+B) (A-B)) (off U V)
  have i : (A+B)*(U*V) = U*V*(A-B) := by
    rw [← Matrix.mul_assoc,r,Matrix.mul_assoc U,u,Matrix.smul_mul,Matrix.mul_smul]
  have j : (A-B)*(V*U) = V*U*(A+B) := by
    rw [← Matrix.mul_assoc,t,Matrix.mul_assoc V,s,Matrix.smul_mul,Matrix.mul_smul]
  simp [Commute,SemiconjBy,cq,off,fromBlocks_multiply,i,j]

theorem pure_reflects (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (pa : PureState P) (pb : PureState Q) (tp : P.trace = 1) (tq : Q.trace = 1) :
    Reflects (half P) (half Q) := by
  obtain ⟨_,i,j⟩ := same_scale 6 hp hq pa pb tp tq
  obtain ⟨_,_,p,q⟩ := coordinate_psd 6 (hp.smul (by norm_num : (0:ℝ) ≤ 1/2))
    (hq.smul (by norm_num : (0:ℝ) ≤ 1/2))
  exact reflects_of_scale p q i j


end FormalResearch.Quantum.Renyi.Lower.Six
