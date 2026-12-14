import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

noncomputable section
namespace FormalResearch.Quantum

open Matrix
open scoped ComplexOrder BigOperators

abbrev Sq (I : Type) := Matrix I I ℂ
abbrev Vec (I : Type) := I → ℂ

variable {I J K : Type}

def simple (x : Vec I) (y : Vec J) : Vec (I × J) := fun z => x z.1 * y z.2
def ptOut (M : Sq (I × J)) : Sq (I × J) :=
  Matrix.of fun u v => M (u.1,v.2) (v.1,u.2)
def ptIn (M : Sq (I × J)) : Sq (I × J) :=
  Matrix.of fun u v => M (v.1,u.2) (u.1,v.2)

/-- Decomposability in the notebook's input-output Choi convention. -/
def Decomposable (M : Sq (I × J)) : Prop :=
  ∃ D T, D.PosSemidef ∧ T.PosSemidef ∧ M = D + ptOut T

def PPT (H : Sq (I × J)) : Prop := H.PosSemidef ∧ (ptOut H).PosSemidef

def swapOut : (I × J) × (I × J) ≃ (I × J) × (I × J) where
  toFun k := ((k.1.1,k.2.2),(k.2.1,k.1.2))
  invFun k := ((k.1.1,k.2.2),(k.2.1,k.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

def swapIn : (I × J) × (I × J) ≃ (I × J) × (I × J) where
  toFun k := ((k.2.1,k.1.2),(k.1.1,k.2.2))
  invFun k := ((k.2.1,k.1.2),(k.1.1,k.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype I] [Fintype J] [Fintype K]

def quad (M : Sq I) (x : Vec I) := star x ⬝ᵥ M *ᵥ x

def BlockPositive (M : Sq (I × J)) : Prop :=
  ∀ x y, 0 ≤ quad M (simple x y)

theorem quad_sum (M : Sq I) (x : Vec I) :
    quad M x = ∑ i, ∑ j, star (x i) * M i j * x j := by
  simp only [quad,dotProduct,mulVec,Pi.star_apply,Finset.mul_sum,mul_assoc]

theorem quad_pairs (M : Sq I) (x : Vec I) :
    quad M x = ∑ ij : I × I, star (x ij.1) * M ij.1 ij.2 * x ij.2 := by
  rw [quad_sum,Fintype.sum_prod_type]

theorem trace_pairs (M N : Sq I) :
    (M*N).trace = ∑ ij : I × I, M ij.1 ij.2 * N ij.2 ij.1 := by
  simp only [Fintype.sum_prod_type,Matrix.trace,diag_apply,Matrix.mul_apply]

theorem partial_out_quad (M : Sq (I × J)) (x : Vec I) (y : Vec J) :
    quad (ptOut M) (simple x y) = quad M (simple x (star y)) := by
  rw [quad_pairs,quad_pairs]
  apply Fintype.sum_equiv swapOut
  rintro ⟨⟨i,b⟩,⟨j,c⟩⟩
  change star (x i * y b) * M (i,c) (j,b) * (x j * y c) =
    star (x i * star (y c)) * M (i,c) (j,b) * (x j * star (y b))
  simp only [star_mul,star_star]
  ring

theorem partial_in_quad (M : Sq (I × J)) (x : Vec I) (y : Vec J) :
    quad (ptIn M) (simple x y) = quad M (simple (star x) y) := by
  rw [quad_pairs,quad_pairs]
  apply Fintype.sum_equiv swapIn
  rintro ⟨⟨i,b⟩,⟨j,c⟩⟩
  change star (x i * y b) * M (j,b) (i,c) * (x j * y c) =
    star (star (x j) * y b) * M (j,b) (i,c) * (star (x i) * y c)
  simp only [star_mul,star_star]
  ring

theorem partial_trace_swap (M N : Sq (I × J)) :
    (ptOut M*N).trace = (M*ptOut N).trace := by
  rw [trace_pairs,trace_pairs]
  apply Fintype.sum_equiv swapOut
  intro k
  rfl

theorem quad_add (M N : Sq I) (x : Vec I) :
    quad (M+N) x = quad M x + quad N x := by
  rw [quad,add_mulVec,dotProduct_add]
  rfl

theorem quad_compress (M : Sq I) (L : Matrix I J ℂ) (z : Vec J) :
    quad (Lᴴ*M*L) z = quad M (L *ᵥ z) := by
  unfold quad
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,star_mulVec]

theorem quad_nonneg {M : Sq I} (h : M.PosSemidef) (x : Vec I) : 0 ≤ quad M x :=
  h.dotProduct_mulVec_nonneg x


end FormalResearch.Quantum
