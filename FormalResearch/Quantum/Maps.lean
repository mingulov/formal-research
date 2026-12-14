import FormalResearch.Quantum.Forms
import Mathlib.Analysis.Matrix.Order

/-!
# Choi matrices in input-output order

Use the positive semidefinite cone of all complex matrices, not its real
slice. The product test implies positivity on arbitrary PSD inputs, and
the reshuffled square acts as the tensor product on all elementary tensors.
-/

noncomputable section
namespace FormalResearch.Quantum

open Matrix
open scoped MatrixOrder ComplexOrder

variable {I J : Type} [Fintype I] [Fintype J]

theorem trace_nonneg_product {M N : Sq I} (hm : M.PosSemidef) (hn : N.PosSemidef) :
    0 ≤ (M*N).trace := by
  classical
  obtain ⟨L,eq⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hn.nonneg
  rw [eq,star_eq_conjTranspose,trace_mul_cycle',← Matrix.mul_assoc]
  exact (hm.mul_mul_conjTranspose_same L).trace_nonneg

theorem ppt_dual {M H : Sq (I × J)} (hm : Decomposable M) (hh : PPT H) :
    0 ≤ (M*H).trace := by
  obtain ⟨D,T,hd,ht,rfl⟩ := hm
  rw [Matrix.add_mul,Matrix.trace_add,partial_trace_swap]
  exact add_nonneg (trace_nonneg_product hd hh.1) (trace_nonneg_product ht hh.2)

theorem decomposable_block {M : Sq (I × J)} (hm : Decomposable M) :
    BlockPositive M := by
  obtain ⟨D,T,hd,ht,rfl⟩ := hm
  intro x y
  rw [quad_add,partial_out_quad]
  exact add_nonneg (quad_nonneg hd _) (quad_nonneg ht _)

omit [Fintype I] [Fintype J] in
theorem isHermitian_pt {M : Sq (I × J)} (hM : M.IsHermitian) : (ptOut M).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  exact hM.apply _ _

omit [Fintype I] [Fintype J] in
theorem decomposable_hermitian {M : Sq (I × J)} (hm : Decomposable M) : M.IsHermitian := by
  obtain ⟨D,T,hd,ht,rfl⟩ := hm
  exact hd.isHermitian.add (isHermitian_pt ht.isHermitian)

/-- Map determined by a Choi matrix C: its (i,j) input block is the
image of the elementary matrix Eᵢⱼ. -/
def action (C : Sq (I × J)) : Sq I →ₗ[ℂ] Sq J where
  toFun X := Matrix.of fun b d => ∑ ij : I × I, C (ij.1,b) (ij.2,d) * X ij.1 ij.2
  map_add' X Y := by
    ext b d : 1
    simp only [Matrix.of_apply,Matrix.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' r X := by
    ext b d : 1
    simp only [Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

def Positive (Φ : Sq I →ₗ[ℂ] Sq J) := ∀ X, X.PosSemidef → (Φ X).PosSemidef

omit [Fintype J] in
theorem action_apply (C : Sq (I × J)) (X : Sq I) (b d : J) :
    action C X b d = ∑ ij : I × I, C (ij.1,b) (ij.2,d) * X ij.1 ij.2 := rfl

omit [Fintype J] in
theorem action_unit [DecidableEq I] (C : Sq (I × J)) (i j : I) (b d : J) :
    action C (Matrix.single i j 1) b d = C (i,b) (j,d) := by
  rw [action_apply,Fintype.sum_prod_type]
  simp [Matrix.single_apply,ite_and]

omit [Fintype J] in
theorem action_hermitian {C : Sq (I × J)} (hC : C.IsHermitian) {X : Sq I}
    (hX : X.IsHermitian) : (action C X).IsHermitian := by
  apply IsHermitian.ext
  intro b d
  rw [action_apply,action_apply,star_sum]
  apply Fintype.sum_equiv (Equiv.prodComm I I)
  rintro ⟨i,j⟩
  simp only [Equiv.prodComm_apply,star_mul]
  rw [hX.apply,hC.apply,mul_comm]
  rfl

def pureInput (x : Vec I) : Sq I := Matrix.of fun i j => star (x i)*x j

def weave : (J × J) × (I × I) ≃ (I × J) × (I × J) where
  toFun p := ((p.2.1,p.1.1),(p.2.2,p.1.2))
  invFun p := ((p.1.2,p.2.2),(p.1.1,p.2.1))
  left_inv _ := rfl
  right_inv _ := rfl

theorem action_pure (C : Sq (I × J)) (x : Vec I) (y : Vec J) :
    quad (action C (pureInput x)) y = quad C (simple x y) := by
  rw [quad_pairs,quad_pairs]
  simp only [action_apply,Finset.mul_sum,Finset.sum_mul]
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv weave
  rintro ⟨⟨b,d⟩,⟨i,j⟩⟩
  change star (y b)*(C (i,b) (j,d)*(star (x i)*x j))*y d =
    star (x i*y b)*C (i,b) (j,d)*(x j*y d)
  rw [star_mul]
  ring

theorem factor_sum (L : Sq I) : Lᴴ*L = ∑ i, pureInput (L i) := by
  ext i j : 1
  simp only [Matrix.mul_apply,conjTranspose_apply,Matrix.sum_apply,pureInput,of_apply]

theorem quad_sum_matrix {K : Type} [Fintype K] (f : K → Sq I) (x : Vec I) :
    quad (∑ i, f i) x = ∑ i, quad (f i) x := by
  simp only [quad_pairs,Matrix.sum_apply,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_comm

theorem positive_of_block {C : Sq (I × J)} (hC : C.IsHermitian) (h : BlockPositive C) :
    Positive (action C) := by
  classical
  intro X hx
  apply PosSemidef.of_dotProduct_mulVec_nonneg (action_hermitian hC hx.isHermitian)
  intro y
  change 0 ≤ quad (action C X) y
  obtain ⟨L,eq⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx.nonneg
  rw [eq,star_eq_conjTranspose,factor_sum,map_sum,quad_sum_matrix]
  exact Finset.sum_nonneg fun i _ => (h _ _).trans (action_pure C (L i) y).ge

def tensor (X Y : Sq I) : Sq (I × I) :=
  Matrix.of fun i j => X i.1 j.1 * Y i.2 j.2

def square (C : Sq (I × J)) : Sq ((I × I) × (J × J)) :=
  Matrix.of fun i j =>
    C (i.1.1,i.2.1) (j.1.1,j.2.1) * C (i.1.2,i.2.2) (j.1.2,j.2.2)

omit [Fintype I] [Fintype J] in
theorem square_hermitian {C : Sq (I × J)} (hC : C.IsHermitian) :
    (square C).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  simp only [square,of_apply,star_mul,hC.apply]
  exact mul_comm _ _

omit [Fintype J] in
theorem square_action (C : Sq (I × J)) (X Y : Sq I) :
    action (square C) (tensor X Y) = tensor (action C X) (action C Y) := by
  ext b d : 1
  simp only [action_apply,tensor,Matrix.of_apply,Finset.sum_mul,Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv weave.symm
  rintro ⟨⟨i,j⟩,⟨k,l⟩⟩
  change C (i,b.1) (k,d.1) * C (j,b.2) (l,d.2) * (X i k * Y j l) =
    (C (i,b.1) (k,d.1) * X i k) * (C (j,b.2) (l,d.2) * Y j l)
  ring


end FormalResearch.Quantum
