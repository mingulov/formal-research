import FormalResearch.Quantum.TernaryObservable
import FormalResearch.Quantum.BlockEntropy

/-!
# Operational erasure sectors

The two subnormalized states have disjoint revealing parts and an
identical, orthogonal common part. Revealing masses may be unequal:
the experiment need not start with a fair bit.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Matrix
open scoped MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M D A B C P Q : Sq ι}

def OrthogonalStates (A B C : Sq ι) : Prop :=
  A.PosSemidef ∧ B.PosSemidef ∧ C.PosSemidef ∧ A*B = 0 ∧ A*C = 0 ∧ B*C = 0

def ErasureSplit (M D : Sq ι) : Prop :=
  ∃ A B C : Sq ι, OrthogonalStates A B C ∧ M = A+B+C ∧ D = A-B

/-- The fair sector occurs with *the same subnormalized state* in
each bit branch. The support of each of the other two parts identifies
the bit perfectly. Any of the three parts may vanish. -/
def ErasureExperiment (P Q : Sq ι) : Prop :=
  ∃ A B C : Sq ι, OrthogonalStates A B C ∧ P = A+C ∧ Q = B+C

omit [DecidableEq ι] in
theorem OrthogonalStates.scale_last (e : OrthogonalStates A B C)
    {r : ℝ} (hr : 0 ≤ r) : OrthogonalStates A B (r • C) :=
  ⟨e.1,e.2.1,e.2.2.1.smul hr,e.2.2.2.1,by rw [Matrix.mul_smul,e.2.2.2.2.1,smul_zero],
    by rw [Matrix.mul_smul,e.2.2.2.2.2,smul_zero]⟩

omit [DecidableEq ι] in
theorem erasure_experiment_iff :
    ErasureExperiment P Q ↔ ErasureSplit (P+Q) (P-Q) := by
  constructor
  · rintro ⟨A,B,C,s,rfl,rfl⟩
    exact ⟨A,B,(2:ℝ) • C,s.scale_last (by norm_num),by rw [two_smul]; abel,by abel⟩
  rintro ⟨A,B,C,s,m,d⟩
  refine ⟨A,B,(1/2:ℝ) • C,s.scale_last (by norm_num),?_,?_⟩
  · have e : (2:ℝ) • P = (2:ℝ) • A + C := by
      rw [two_smul,two_smul,show P+P = (P+Q)+(P-Q) by abel,m,d]
      abel
    have f := congrArg (fun T => (1/2:ℝ) • T) e
    simpa only [smul_add,smul_smul,show (1/2:ℝ)*2 = 1 by norm_num,one_smul] using f
  · have e : (2:ℝ) • Q = (2:ℝ) • B + C := by
      rw [two_smul,two_smul,show Q+Q = (P+Q)-(P-Q) by abel,m,d]
      abel
    have f := congrArg (fun T => (1/2:ℝ) • T) e
    simpa only [smul_add,smul_smul,show (1/2:ℝ)*2 = 1 by norm_num,one_smul] using f

omit [DecidableEq ι] in
private theorem sector_pos (hm : M.PosSemidef) (ha : A.IsHermitian) (ia : A*A = A)
    (comm : A*M = M*A) : (M*A).PosSemidef := by
  have v := hm.conjTranspose_mul_mul_same A
  rwa [ha.eq,comm,Matrix.mul_assoc,ia] at v

omit [DecidableEq ι] in
private theorem sector_perp (comm : A*M = M*A) (h : A*B = 0) : (M*A)*(M*B) = 0 := by
  rw [← Matrix.mul_assoc,Matrix.mul_assoc M A M,comm,Matrix.mul_assoc,
    Matrix.mul_assoc,h,Matrix.mul_zero,Matrix.mul_zero]

theorem QuantumErasure.split (e : QuantumErasure M D) (hm : M.PosSemidef)
    (hd : D.IsHermitian) : ErasureSplit M D := by
  obtain ⟨T,ht,t3,td⟩ := e
  have comm := ternary_commute hm.isHermitian hd ht td
  let X := (1/2:ℝ) • (T*T+T)
  let Y := (1/2:ℝ) • (T*T-T)
  let Z : Sq ι := 1-T*T
  have xt : X*T = X := by
    unfold X
    rw [Matrix.smul_mul,Matrix.add_mul,t3,add_comm]
  have yt : Y*T = -Y := by
    unfold Y
    rw [Matrix.smul_mul,Matrix.sub_mul,t3,← neg_sub,smul_neg]
  have zt : Z*T = 0 := by
    rw [show Z = 1-T*T from rfl,Matrix.sub_mul,Matrix.one_mul,t3,sub_self]
  have xx : X*X = X := by
    change X*((1/2:ℝ) • (T*T+T)) = X
    rw [Matrix.mul_smul,Matrix.mul_add,← Matrix.mul_assoc,xt,xt,← two_smul ℝ X,smul_smul]
    norm_num
  have yy : Y*Y = Y := by
    change Y*((1/2:ℝ) • (T*T-T)) = Y
    rw [Matrix.mul_smul,Matrix.mul_sub,← Matrix.mul_assoc,yt,Matrix.neg_mul,yt,neg_neg,
      sub_neg_eq_add,← two_smul ℝ Y,smul_smul]
    norm_num
  have zz : Z*Z = Z := by
    change Z*(1-T*T) = Z
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,zt,Matrix.zero_mul,sub_zero]
  have xy : X*Y = 0 := by
    unfold Y
    rw [Matrix.mul_smul,Matrix.mul_sub,← Matrix.mul_assoc,xt,xt,sub_self,smul_zero]
  have xz : X*Z = 0 := by
    unfold Z
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,xt,xt,sub_self]
  have yz : Y*Z = 0 := by
    unfold Z
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,yt,Matrix.neg_mul,yt,neg_neg,sub_self]
  have t2 : (T*T).IsHermitian := by rw [IsHermitian,conjTranspose_mul,ht.eq]
  have xh : X.IsHermitian := (t2.add ht).smul (star_trivial _)
  have yh : Y.IsHermitian := (t2.sub ht).smul (star_trivial _)
  have zh : Z.IsHermitian := isHermitian_one.sub t2
  have c2 : T*T*M = M*(T*T) := by
    rw [Matrix.mul_assoc,comm,← Matrix.mul_assoc,comm,Matrix.mul_assoc]
  have xc : X*M = M*X := by
    unfold X
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,c2,comm]
  have yc : Y*M = M*Y := by
    unfold Y
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,Matrix.mul_sub,c2,comm]
  have zc : Z*M = M*Z := by
    unfold Z
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,c2]
  have sum : X+Y+Z = 1 := by
    unfold X Y Z
    rw [← smul_add,show T*T+T+(T*T-T) = (2:ℝ) • (T*T) by rw [two_smul]; abel,
      smul_smul,show (1/2:ℝ)*2 = 1 by norm_num,one_smul]
    abel
  have diff : X-Y = T := by
    unfold X Y
    rw [← smul_sub,show T*T+T-(T*T-T) = (2:ℝ) • T by rw [two_smul]; abel,
      smul_smul,show (1/2:ℝ)*2 = 1 by norm_num,one_smul]
  exact ⟨M*X,M*Y,M*Z,⟨sector_pos hm xh xx xc,sector_pos hm yh yy yc,sector_pos hm zh zz zc,
    sector_perp xc xy,sector_perp xc xz,sector_perp yc yz⟩,
    by rw [← Matrix.mul_add,← Matrix.mul_add,sum,Matrix.mul_one],
    by rw [← Matrix.mul_sub,diff,td]⟩

end FormalResearch.Quantum.Erasure
