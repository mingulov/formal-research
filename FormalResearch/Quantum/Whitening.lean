import FormalResearch.Quantum.TrialSplit

/-!
# Simultaneous diagonalization by congruence, not by a common eigenbasis

For A positive definite and B Hermitian take V = sqrt(A⁻¹) U, where U
diagonalizes sqrt(A⁻¹) B sqrt(A⁻¹). Then V*AV = I, V*BV is real
diagonal, and VV* = A⁻¹. The frame uses V eᵢ eᵢ* V*.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker BigOperators

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

structure Whitening (A B : Sq κ) where
  V : Sq κ
  b : κ → ℝ
  vv : V * Vᴴ = A⁻¹
  first : Vᴴ * A * V = 1
  second : Vᴴ * B * V = diagonal (fun i => (b i:ℂ))

variable {A B : Sq κ}

theorem right_inverse (ha : A.PosDef) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp ha.isUnit)

theorem left_inverse (ha : A.PosDef) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det A).mp ha.isUnit)

theorem whitening_exists (ha : A.PosDef) (hb : B.IsHermitian) :
    Nonempty (Whitening A B) := by
  let S := CFC.sqrt A⁻¹
  have hs : Sᴴ = S := (CFC.sqrt_nonneg A⁻¹).posSemidef.isHermitian.eq
  have sq : S*S = A⁻¹ := by
    rw [← pow_two]
    exact CFC.sq_sqrt _ ha.inv.posSemidef.nonneg
  have h : (S*B*S).IsHermitian := by
    change (S*B*S)ᴴ = S*B*S
    rw [conjTranspose_mul,conjTranspose_mul,hs,hb.eq,Matrix.mul_assoc]
  let U := h.eigenvectorUnitary
  let V := S * (U : Sq κ)
  have uu : (U : Sq κ) * (U : Sq κ)ᴴ = 1 := Unitary.coe_mul_star_self U
  have vv : V * Vᴴ = A⁻¹ := by
    unfold V
    rw [conjTranspose_mul,hs,Matrix.mul_assoc,← Matrix.mul_assoc (U : Sq κ),uu,
      Matrix.one_mul,sq]
  have first : Vᴴ*A*V = 1 := by
    apply mul_eq_one_comm.mp
    rw [← Matrix.mul_assoc,vv,left_inverse ha]
  refine ⟨V,h.eigenvalues,vv,first,?_⟩
  have e := h.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at e
  change (U : Sq κ)ᴴ * (S*B*S) * (U : Sq κ) =
    diagonal (fun i => (h.eigenvalues i:ℂ)) at e
  rw [← e]
  unfold V
  rw [conjTranspose_mul,hs]
  simp only [Matrix.mul_assoc]

def Whitening.slice (w : Whitening A B) (i : κ) :=
  w.V * single i i 1 * w.Vᴴ

theorem Whitening.compress (w : Whitening A B) (X : Sq κ) (i j : κ) :
    w.slice i * X * w.slice j =
      w.V * single i j ((w.Vᴴ*X*w.V) i j) * w.Vᴴ := by
  have eq : w.slice i * X * w.slice j =
      w.V * (single i i 1 * (w.Vᴴ*X*w.V) * single j j 1) * w.Vᴴ := by
    simp only [slice,Matrix.mul_assoc]
  rw [eq,single_mul_mul_single,one_mul,mul_one]

def Whitening.frame (w : Whitening A B) : Frame A B where
  W := w.slice
  b := w.b
  self := by
    intro i
    simp [slice,conjTranspose_mul,conjTranspose_single,Matrix.mul_assoc]
  aij := by
    intro i j
    rw [w.compress,w.first]
    by_cases h : i = j <;> simp [h,Matrix.one_apply,slice]
  bij := by
    intro i j
    rw [w.compress,w.second]
    by_cases h : i = j
    · subst j
      rw [if_pos rfl,diagonal_apply_eq]
      unfold slice
      rw [← Matrix.smul_mul,← Matrix.mul_smul,Matrix.smul_single,Complex.real_smul,mul_one]
    · simp [h]
  total := by
    unfold slice
    rw [← Finset.sum_mul,← Finset.mul_sum,sum_single_one,Matrix.mul_one,w.vv]

theorem Whitening.injective (w : Whitening A B) : Function.Injective w.V.mulVec :=
  Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_det_of_left_inverse w.first))

theorem Whitening.bound (w : Whitening A B) (hp : (A+B).PosDef) (hm : (A-B).PosDef)
    (i : κ) : w.frame.b i ∈ Set.Ioo (-1:ℝ) 1 := by
  have l := hp.conjTranspose_mul_mul_same w.injective
  have r := hm.conjTranspose_mul_mul_same w.injective
  rw [Matrix.mul_add,Matrix.add_mul,w.first,w.second] at l
  rw [Matrix.mul_sub,Matrix.sub_mul,w.first,w.second] at r
  have a := (Complex.pos_iff.mp (l.diag_pos (i:=i))).1
  have b := (Complex.pos_iff.mp (r.diag_pos (i:=i))).1
  simp at a b
  change -1 < w.b i ∧ w.b i < 1
  constructor <;> linarith


end FormalResearch.Quantum.Erasure
