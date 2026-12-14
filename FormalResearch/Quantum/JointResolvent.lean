import FormalResearch.Quantum.TrialSplit

/-!
# Resolvents in a whitening frame

The input states may be singular, although the marginal on its
support is positive definite. The shifted joint state is shown
positive definite by constructing its inverse, not by imposing a
uniform full-rank condition on the two states.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker BigOperators

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

variable {A B : Sq κ} {M D : Sq ι} {x : ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem tilted_pos (hm : M.PosDef) (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef)
    (hx : x ∈ Set.Ioo (-1:ℝ) 1) : (M+x • D).PosDef := by
  rcases le_total 0 x with h|h
  · have eq : M+x • D = (1-x) • M + x • (M+D) := by
      rw [smul_add,sub_smul,one_smul]; abel
    rw [eq]
    exact (hm.smul (sub_pos.mpr hx.2)).add_posSemidef (hp.smul h)
  · have eq : M+x • D = (1+x) • M + (-x) • (M-D) := by
      rw [smul_sub,add_smul,one_smul,neg_smul,neg_smul]; abel
    rw [eq]
    exact (hm.smul (by linarith [hx.1] : 0 < 1+x)).add_posSemidef
      (hn.smul (neg_nonneg.mpr h))

omit [DecidableEq ι] [DecidableEq κ] in
theorem joint_psd (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef)
    (ha : (A+B).PosSemidef) (hb : (A-B).PosSemidef) : (joint M D A B).PosSemidef := by
  have eq : joint M D A B = (1/2:ℝ) •
      (((M+D) ⊗ₖ (A+B)) + ((M-D) ⊗ₖ (A-B))) := by
    ext ⟨i,k⟩ ⟨j,l⟩
    simp only [joint,Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,
      kroneckerMap_apply,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,
      Complex.ofReal_ofNat]
    ring
  rw [eq]
  exact ((hp.kronecker ha).add (hn.kronecker hb)).smul (by norm_num : (0:ℝ) ≤ 1/2)

omit [Fintype ι] [DecidableEq ι] in
theorem Frame.constant (f : Frame A B) (X : Sq ι) :
    f.trial (fun _ => X) = X ⊗ₖ A⁻¹ := by
  rw [← f.total]
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [trial,Matrix.sum_apply,kroneckerMap_apply,Finset.mul_sum]

theorem Frame.inverse_joint (f : Frame A B) (ha : A.PosDef)
    (hi : ∀ i, (M + f.b i • D).PosDef) :
    (joint M D A B) * f.trial (fun i => (M + f.b i • D)⁻¹) = 1 := by
  have eq : f.trial (fun _ => (1 : Sq ι)) * joint M D A B *
      f.trial (fun i => (M + f.b i • D)⁻¹) = f.trial (fun _ => (1 : Sq ι)) := by
    rw [f.contract]
    congr 1
    funext i
    rw [Matrix.one_mul]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hi i).isUnit)
  have h : ((1 : Sq ι) ⊗ₖ A) * f.trial (fun _ => (1 : Sq ι)) = 1 := by
    rw [f.constant,← mul_kronecker_mul,Matrix.one_mul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp ha.isUnit),
      one_kronecker_one]
  have k := congrArg (fun T => ((1 : Sq ι) ⊗ₖ A) * T) eq
  rwa [← Matrix.mul_assoc,← Matrix.mul_assoc,h,Matrix.one_mul] at k

theorem Frame.joint_pos (f : Frame A B) (ha : A.PosDef) (hp : (M+D).PosSemidef)
    (hn : (M-D).PosSemidef) (h1 : (A+B).PosDef) (h2 : (A-B).PosDef)
    (hi : ∀ i, (M + f.b i • D).PosDef) : (joint M D A B).PosDef :=
  (joint_psd hp hn h1.posSemidef h2.posSemidef).posDef_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr
      (Matrix.isUnit_det_of_right_inverse (f.inverse_joint ha hi)))

theorem Frame.inverse_sum (f : Frame A B) (ha : A.PosDef) (hn : ∀ i, 1+x*f.b i ≠ 0) :
    (A+x • B)⁻¹ = ∑ i, (1+x*f.b i)⁻¹ • f.W i := by
  have piece (i j : κ) :
      f.W i * (A+x • B) * ((1+x*f.b j)⁻¹ • f.W j) =
        if i = j then f.W i else 0 := by
    rw [Matrix.mul_smul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
      f.aij,f.bij]
    by_cases h : i = j
    · subst j
      simp only [if_true,smul_smul]
      rw [show f.W i + (x*f.b i) • f.W i = (1+x*f.b i) • f.W i by
        rw [add_smul,one_smul],smul_smul,inv_mul_cancel₀ (hn i),one_smul]
    · simp [h]
  have eq : (∑ i, f.W i) * (A+x • B) * (∑ i, (1+x*f.b i)⁻¹ • f.W i) =
      ∑ i, f.W i := by
    rw [Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    simp only [piece,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [f.total] at eq
  apply Matrix.inv_eq_right_inv
  have h := congrArg (fun T => A*T) eq
  rwa [← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp ha.isUnit),
    Matrix.one_mul] at h

theorem Frame.trace_inverse (f : Frame A B) (ha : A.PosDef) (hn : ∀ i, 1+x*f.b i ≠ 0) :
    ((A+x • B)⁻¹).trace.re = ∑ i, f.weight i/(1+x*f.b i) := by
  rw [f.inverse_sum ha hn,trace_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [trace_smul,Complex.smul_re,smul_eq_mul,div_eq_mul_inv,mul_comm]
  rfl


end FormalResearch.Quantum.Erasure
