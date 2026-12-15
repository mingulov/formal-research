import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Quadratic variational principle for the binary entropy Hessian

Use column vectorization of complex matrices. The two sides of the
Sylvester pencil may differ, which also allows mixed resolvents.
The real part is taken only after evaluating the complex trace.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker BigOperators

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

abbrev Sq (ι : Type) := Matrix ι ι ℂ

def pencil (u : ℝ) (H K : Sq ι) : Sq (ι × ι) :=
  (1-u) • ((1 : Sq ι) ⊗ₖ H) + u • (Kᵀ ⊗ₖ (1 : Sq ι))

def inverseForm (A : Sq ι) (z : ι → ℂ) : ℝ :=
  (star z ⬝ᵥ A⁻¹ *ᵥ z).re

def metricAt (u : ℝ) (H Z : Sq ι) : ℝ := inverseForm (pencil u H H) (vec Z)

def score (u : ℝ) (H Z Y : Sq ι) : ℝ :=
  2 * (Yᴴ * Z).trace.re - (1-u)*(Yᴴ * H * Y).trace.re - u*(Yᴴ * Y * H).trace.re

variable {u : ℝ} {H K A Z Y : Sq ι}

theorem pencil_action (u : ℝ) (H K Y : Sq ι) :
    pencil u H K *ᵥ vec Y = vec ((1-u) • (H*Y) + u • (Y*K)) := by
  simp only [pencil,add_mulVec,smul_mulVec,kronecker_mulVec_vec,transpose_one,
    transpose_transpose,Matrix.mul_one,Matrix.one_mul,vec_add,vec_smul]

theorem pencil_pos (hu : u ∈ Set.Icc (0:ℝ) 1) (h : H.PosDef) (k : K.PosDef) :
    (pencil u H K).PosDef := by
  have one : (1 : Sq ι).PosDef := PosDef.one
  rcases hu.2.eq_or_lt with he|hl
  · subst u
    simpa [pencil] using k.transpose.kronecker one
  exact ((one.kronecker h).smul (sub_pos.mpr hl)).add_posSemidef
    ((k.transpose.kronecker one).posSemidef.smul hu.1)

theorem inv_solve (h : A.PosDef) (z : ι → ℂ) : A *ᵥ A⁻¹ *ᵥ z = z := by
  rw [mulVec_mulVec,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp h.isUnit),
    one_mulVec]

theorem solve_inv (h : A.PosDef) (z : ι → ℂ) : A⁻¹ *ᵥ A *ᵥ z = z := by
  rw [mulVec_mulVec,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det A).mp h.isUnit),
    one_mulVec]

omit [DecidableEq ι] in
theorem real_pair_flip (x y : ι → ℂ) : (star x ⬝ᵥ y).re = (star y ⬝ᵥ x).re := by
  rw [star_dotProduct]
  rfl

theorem form_variational (h : A.PosDef) (z y : ι → ℂ) :
    2 * (star y ⬝ᵥ z).re - (star y ⬝ᵥ A *ᵥ y).re ≤ inverseForm A z := by
  let t := A⁻¹ *ᵥ z
  have eq : A *ᵥ t = z := inv_solve h z
  have cross : (star t ⬝ᵥ A *ᵥ y).re = (star y ⬝ᵥ z).re := by
    rw [dotProduct_mulVec,← h.isHermitian.eq,← star_mulVec,eq,real_pair_flip]
  have nn := (Complex.nonneg_iff.mp
    (h.posSemidef.dotProduct_mulVec_nonneg (t-y))).1
  rw [star_sub,mulVec_sub,eq,sub_dotProduct,dotProduct_sub,dotProduct_sub,
    Complex.sub_re,Complex.sub_re,Complex.sub_re,cross,real_pair_flip t z] at nn
  change _ ≤ (star z ⬝ᵥ t).re
  linarith

theorem score_eq (u : ℝ) (H Z Y : Sq ι) :
    score u H Z Y = 2 * (star (vec Y) ⬝ᵥ vec Z).re -
      (star (vec Y) ⬝ᵥ pencil u H H *ᵥ vec Y).re := by
  rw [pencil_action,star_vec_dotProduct_vec,star_vec_dotProduct_vec]
  simp only [score,Matrix.mul_add,Matrix.mul_smul,trace_add,trace_smul,Complex.add_re,
    Complex.smul_re,smul_eq_mul,Matrix.mul_assoc]
  ring

theorem trial_lower (hu : u ∈ Set.Icc (0:ℝ) 1) (h : H.PosDef) (Z Y : Sq ι) :
    score u H Z Y ≤ metricAt u H Z := by
  rw [score_eq]
  exact form_variational (pencil_pos hu h h) _ _

theorem score_attained (hu : u ∈ Set.Icc (0:ℝ) 1) (h : H.PosDef) (Z : Sq ι) :
    ∃ Y, score u H Z Y = metricAt u H Z := by
  have hp := pencil_pos hu h h
  obtain ⟨Y,hy⟩ := vec_bijective.surjective ((pencil u H H)⁻¹ *ᵥ vec Z)
  refine ⟨Y,?_⟩
  rw [score_eq,hy,inv_solve hp,real_pair_flip]
  unfold metricAt inverseForm
  ring


end FormalResearch.Quantum.Erasure
