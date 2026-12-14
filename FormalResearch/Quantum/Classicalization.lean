import FormalResearch.Quantum.PencilLaw

/-!
# One-sided classicalization at each interpolation parameter

The spectral law depends on M,D and u but not on A,B. This independence
is essential: a single law works simultaneously at all positive shifts of
the second marginal and for both signs of its contrast.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker BigOperators

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

variable {A B : Sq κ} {M D H Z Y : Sq ι} {u : ℝ}

omit [Fintype κ] [DecidableEq κ] in
theorem symmetric_contrast (ha : A.PosDef) (hp : (A+B).PosDef) : B.IsHermitian := by
  have eq := hp.isHermitian.eq
  rw [conjTranspose_add,ha.isHermitian.eq] at eq
  exact add_left_cancel eq

theorem PointLaw.compare (p : PointLaw u M D) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hm : M.PosDef) (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef)
    (ha : A.PosDef) (hb : (A+B).PosDef) (hc : (A-B).PosDef) :
    (joint M D A B).PosDef ∧
    (∑ j, p.p j * ((A+p.x j • B)⁻¹).trace.re) ≤
      metricAt u (joint M D A B) (M ⊗ₖ (1 : Sq κ)) := by
  obtain ⟨w⟩ := whitening_exists ha (symmetric_contrast ha hb)
  let f := w.frame
  have hi (i) : (M+f.b i • D).PosDef := tilted_pos hm hp hn (w.bound hb hc i)
  have hj := f.joint_pos ha hp hn hb hc hi
  refine ⟨hj,le_trans (le_of_eq ?_) (f.comparison hu hj hi)⟩
  have row (j) : ((A+p.x j • B)⁻¹).trace.re =
      ∑ i, f.weight i/(1+p.x j*f.b i) := by
    apply f.trace_inverse ha
    intro i
    rw [mul_comm]
    exact (denom_pos (p.range j) (w.bound hb hc i)).ne'
  simp only [row,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [p.marginal _ (w.bound hb hc i),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (p.x j) (f.b i),← mul_div_assoc,← mul_div_assoc,mul_comm (p.p j)]

/-- Equations (1) and the pre-integration form of (3) from ERASURE.md.
The quantifiers cover all finite dimensions and complex Hermitian data. -/
theorem pointwise_classicalization (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hm : M.PosDef) (tr : M.trace = 1) (hp : (M+D).PosSemidef)
    (hn : (M-D).PosSemidef) :
    ∃ p : PointLaw u M D, ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (A B : Sq κ),
      A.PosDef → (A+B).PosDef → (A-B).PosDef →
      (∑ j, p.p j * ((A+p.x j • B)⁻¹).trace.re) ≤
        metricAt u (joint M D A B) (M ⊗ₖ (1 : Sq κ)) := by
  obtain ⟨p⟩ := point_law hu hm tr hp hn
  refine ⟨p,?_⟩
  intro κ _ _ A B ha hb hc
  exact (p.compare hu hm hp hn ha hb hc).2

theorem metric_solution (hu : u ∈ Set.Icc (0:ℝ) 1) (hh : H.PosDef)
    (left : H * Y = Z) (right : Y * H = Z) :
    metricAt u H Z = (Zᴴ * Y).trace.re := by
  have eq : pencil u H H *ᵥ vec Y = vec Z := by
    rw [pencil_action,left,right,← add_smul,sub_add_cancel,one_smul]
  have sol := solve_inv (pencil_pos hu hh hh) (vec Y)
  rw [eq] at sol
  unfold metricAt inverseForm
  rw [sol,star_vec_dotProduct_vec]

theorem metric_identity (hu : u ∈ Set.Icc (0:ℝ) 1) (hh : H.PosDef) :
    metricAt u H 1 = (H⁻¹).trace.re := by
  rw [metric_solution hu hh (right_inverse hh) (left_inverse hh),conjTranspose_one,
    Matrix.one_mul]

theorem metric_unperturbed (hu : u ∈ Set.Icc (0:ℝ) 1) (hm : M.PosDef)
    (tr : M.trace = 1) (ha : A.PosDef) :
    metricAt u (M ⊗ₖ A) (M ⊗ₖ (1 : Sq κ)) = (A⁻¹).trace.re := by
  have l : (M ⊗ₖ A) * ((1 : Sq ι) ⊗ₖ A⁻¹) = M ⊗ₖ (1 : Sq κ) := by
    rw [← mul_kronecker_mul,Matrix.mul_one,right_inverse ha]
  have r : ((1 : Sq ι) ⊗ₖ A⁻¹) * (M ⊗ₖ A) = M ⊗ₖ (1 : Sq κ) := by
    rw [← mul_kronecker_mul,Matrix.one_mul,left_inverse ha]
  rw [metric_solution hu (hm.kronecker ha) l r,conjTranspose_kronecker,conjTranspose_one,
    hm.isHermitian.eq,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,trace_kronecker,
    tr,one_mul]


end FormalResearch.Quantum.Erasure
