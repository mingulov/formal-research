import FormalResearch.Quantum.IntrinsicGap

/-!
# The two kernel constraints at zero gap

For A = C(M), B = C(D), let z = A⁻¹d and q = A⁻¹Bz. Then
(A−B)(z+q) = (A+B)(z−q) = d−Bq. The sum of the two corresponding
nonnegative energies is twice the moment gap. At equality the two
vectors lie in opposite kernels. Continuity of these explicit vectors,
not just existence in a sum of ranges, lets us pass to the endpoint.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Matrix Real Set Filter
open scoped MatrixOrder ComplexOrder Kronecker Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B M D : Sq ι} {u : ℝ}

omit [DecidableEq ι] in
theorem kernel_of_zero_energy (ha : A.PosSemidef) {x : ι → ℂ}
    (h : (star x ⬝ᵥ A *ᵥ x).re = 0) : A *ᵥ x = 0 := by
  apply (ha.dotProduct_mulVec_zero_iff x).mp
  exact Complex.ext h (Complex.nonneg_iff.mp (ha.dotProduct_mulVec_nonneg x)).2.symm

theorem zero_energy_split (ha : A.PosDef) (hp : (A+B).PosSemidef)
    (hn : (A-B).PosSemidef) (d z q : ι → ℂ)
    (hz : z = A⁻¹ *ᵥ d) (hq : q = A⁻¹ *ᵥ B *ᵥ z)
    (gap : inverseForm A d - inverseForm A (B *ᵥ z) = 0) :
    (A-B) *ᵥ (z+q) = 0 ∧ (A+B) *ᵥ (z-q) = 0 := by
  have hb : B.IsHermitian := by
    have e := hp.isHermitian.eq
    rw [conjTranspose_add,ha.isHermitian.eq] at e
    exact add_left_cancel e
  have az : A *ᵥ z = d := by rw [hz,inv_solve ha]
  have aq : A *ᵥ q = B *ᵥ z := by rw [hq,inv_solve ha]
  have first : (A-B) *ᵥ (z+q) = d - B *ᵥ q := by
    rw [sub_mulVec,mulVec_add,mulVec_add,az,aq]
    abel
  have second : (A+B) *ᵥ (z-q) = d - B *ᵥ q := by
    rw [add_mulVec,mulVec_sub,mulVec_sub,az,aq]
    abel
  have cross : (star z ⬝ᵥ B *ᵥ q).re = inverseForm A (B *ᵥ z) := by
    unfold inverseForm
    rw [dotProduct_mulVec,← hb.eq,← star_mulVec,hb.eq,hq]
  have ez : (star z ⬝ᵥ d).re = inverseForm A d := by
    rw [real_pair_flip,hz]
    rfl
  have pair : (star (z+q) ⬝ᵥ (A-B) *ᵥ (z+q)).re +
      (star (z-q) ⬝ᵥ (A+B) *ᵥ (z-q)).re = 0 := by
    rw [first,second,star_add,star_sub,add_dotProduct,sub_dotProduct,
      Complex.add_re,Complex.sub_re,dotProduct_sub,Complex.sub_re,cross,ez]
    linarith
  have r := (Complex.nonneg_iff.mp (hn.dotProduct_mulVec_nonneg (z+q))).1
  have s := (Complex.nonneg_iff.mp (hp.dotProduct_mulVec_nonneg (z-q))).1
  exact ⟨kernel_of_zero_energy hn (by linarith),kernel_of_zero_energy hp (by linarith)⟩

theorem pen_split (hu : u ∈ Icc (0:ℝ) 1) (hm : M.PosDef)
    (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef)
    (h : pencilGap M D u = 0) :
    pencilOf u (M-D) *ᵥ (scoreVector M D u + refinedVector M D u) = 0 ∧
    pencilOf u (M+D) *ᵥ (scoreVector M D u - refinedVector M D u) = 0 := by
  have p := pencilOf_tilt u 1 M D
  have n := pencilOf_tilt u (-1) M D
  simp only [one_smul] at p
  simp only [neg_smul,one_smul,← sub_eq_add_neg] at n
  rw [n,p]
  obtain ⟨r,s⟩ := pencilOf_bd hu hp hn
  exact zero_energy_split (pencil_pos hu hm hm) r s (vec D) _ _ rfl rfl h


theorem interior_kernel (ha : A.PosSemidef) (hu : u ∈ Ioo (0:ℝ) 1) {x : ι × ι → ℂ}
    (h : pencilOf u A *ᵥ x = 0) :
    pencilOf 0 A *ᵥ x = 0 ∧ pencilOf 1 A *ᵥ x = 0 := by
  have a := pencilOf_psd (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩) ha
  have b := pencilOf_psd (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩) ha
  have decomp : pencilOf u A = (1-u) • pencilOf 0 A + u • pencilOf 1 A := by
    simp [pencilOf,pencil]
  have en : (1-u) * (star x ⬝ᵥ pencilOf 0 A *ᵥ x).re +
      u * (star x ⬝ᵥ pencilOf 1 A *ᵥ x).re = 0 := by
    have e := congrArg (fun y => (star x ⬝ᵥ y).re) h
    simp only [decomp,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,
      Complex.add_re,Complex.smul_re,smul_eq_mul,dotProduct_zero,Complex.zero_re] at e
    exact e
  have c := (Complex.nonneg_iff.mp (a.dotProduct_mulVec_nonneg x)).1
  have d := (Complex.nonneg_iff.mp (b.dotProduct_mulVec_nonneg x)).1
  constructor
  · apply kernel_of_zero_energy a
    refine le_antisymm ?_ c
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hu.2)
    rw [mul_zero]
    linarith only [en,mul_nonneg hu.1.le d]
  · apply kernel_of_zero_energy b
    refine le_antisymm ?_ d
    apply le_of_mul_le_mul_left _ hu.1
    rw [mul_zero]
    linarith only [en,mul_nonneg (sub_nonneg.mpr hu.2.le) c]

theorem limit_kernel (ha : A.PosSemidef) {f : ℝ → ι × ι → ℂ}
    (hf : ContinuousOn f (Icc (0:ℝ) 1))
    (h : ∀ t ∈ Ioo (0:ℝ) 1, pencilOf t A *ᵥ f t = 0) {X : Sq ι} (hx : vec X = f 0) :
    A*X = 0 ∧ X*A = 0 := by
  have lim (B : Sq (ι × ι)) (hb : ∀ t ∈ Ioo (0:ℝ) 1, B *ᵥ f t = 0) :
      B *ᵥ vec X = 0 := by
    have ht : Tendsto (fun u => B *ᵥ f u) (𝓝[>] 0) (𝓝 (B *ᵥ f 0)) := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
      exact ((mul_vec_cont_on continuousOn_const hf) _ ⟨le_rfl,zero_le_one⟩).mono
        Ioo_subset_Icc_self
    rw [hx]
    refine tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact hb t ht
  have a := lim (pencilOf 0 A) (fun t ht => (interior_kernel ha ht (h t ht)).1)
  have b := lim (pencilOf 1 A) (fun t ht => (interior_kernel ha ht (h t ht)).2)
  simp only [pencilOf,pencil_action,sub_zero,one_smul,zero_smul,add_zero,sub_self,zero_add] at a b
  exact ⟨vec_bijective.injective (a.trans vec_zero.symm),
    vec_bijective.injective (b.trans vec_zero.symm)⟩

/-- At equality M⁻¹D splits into two summands supported on the
two opposite kernels, on both the left and the right. -/
theorem UniformAvg.gap_kernels (m : UniformAvg) (p : Laws M D)
    (hm : M.PosDef) (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef)
    (eq : m.momentGap p = 0) :
    ∃ X Y : Sq ι, M * (X+Y) = D ∧ (M-D)*X = 0 ∧ X*(M-D) = 0 ∧
      (M+D)*Y = 0 ∧ Y*(M+D) = 0 := by
  have e (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) :=
    pen_split (Ioo_subset_Icc_self hu) hm hp hn
      (m.gap_vanish p hm hp hn eq (Ioo_subset_Icc_self hu))
  obtain ⟨X,hx⟩ := vec_bijective.surjective (scoreVector M D 0 + refinedVector M D 0)
  obtain ⟨Y,hy⟩ := vec_bijective.surjective (scoreVector M D 0 - refinedVector M D 0)
  have x := limit_kernel hn ((scoreVector_cont hm D).add (refinedVector_cont hm D))
    (fun t ht => (e t ht).1) hx
  have y := limit_kernel hp ((scoreVector_cont hm D).sub (refinedVector_cont hm D))
    (fun t ht => (e t ht).2) hy
  refine ⟨(1/2:ℝ) • X,(1/2:ℝ) • Y,?_,?_,?_,?_,?_⟩
  · have v : vec ((1/2:ℝ) • X + (1/2:ℝ) • Y) = scoreVector M D 0 := by
      rw [← smul_add,vec_smul,vec_add,hx,hy,show scoreVector M D 0 + refinedVector M D 0 +
        (scoreVector M D 0 - refinedVector M D 0) = (2:ℝ) • scoreVector M D 0 by
          rw [two_smul]; abel,smul_smul,show (1/2:ℝ)*2 = 1 by norm_num,one_smul]
    have w : pencilOf 0 M *ᵥ scoreVector M D 0 = vec D :=
      inv_solve (pencil_pos ⟨le_rfl,zero_le_one⟩ hm hm) _
    rw [← v,pencilOf,pencil_action,sub_zero,one_smul,zero_smul,add_zero] at w
    exact vec_bijective.injective w
  · rw [Matrix.mul_smul,x.1,smul_zero]
  · rw [Matrix.smul_mul,x.2,smul_zero]
  · rw [Matrix.mul_smul,y.1,smul_zero]
  · rw [Matrix.smul_mul,y.2,smul_zero]

end FormalResearch.Quantum.Erasure
