import FormalResearch.Quantum.Coordinates
import FormalResearch.Quantum.Maps
import FormalResearch.Quantum.Margins
import FormalResearch.Quantum.Lift

/-! The qubit-to-qutrit witness, as a statement about all complex PSD inputs. -/

noncomputable section
namespace FormalResearch.Quantum.Data23

open Matrix Packed Lift
open scoped MatrixOrder ComplexOrder

variable {I : Type} {n : ℕ}

def readTable (e : I ≃ Fin n) (a : ℕ → ℕ) : Sq I :=
  (table n a).submatrix e e

theorem read_apply (e : I ≃ Fin n) (a : ℕ → ℕ) (u v : I) :
    readTable e a u v = (raw e a u v : ℂ) := rfl

def C := readTable atom aC
def T := readTable atom aT
def D := readTable atom aD
def W := readTable site aW
def H := readTable site aH
def G := readTable site aG
def R := readTable pairNo aR
def P := readTable pairNo aP
def S := readTable rowNo aS

theorem choi_entries (u v : Atom) : C u v = (sourceC (atom u) (atom v) : ℂ) := by
  rw [C,read_apply,raw,source_checked]

theorem choi_decomposable : Decomposable C := by
  refine ⟨D,T,psdD.submatrix atom,psdT.submatrix atom,?_⟩
  ext u v : 1
  simp only [C,D,T,ptOut,Matrix.add_apply,Matrix.of_apply,read_apply,
    one_checked,Int.cast_add]

theorem square_entries : square C = W := by
  ext u v : 1
  simp only [square,C,W,Matrix.of_apply,read_apply,square_checked,Int.cast_mul]

theorem ppt_witness : PPT H := by
  have eq : ptOut H = G := by
    ext u v : 1
    simp only [H,G,ptOut,Matrix.of_apply,read_apply,transpose_checked]
  exact ⟨psdH.submatrix site,eq.symm ▸ (show G.PosSemidef from psdG.submatrix site)⟩

theorem cast_collect (p : Pair) (f : Row → ℤ) :
    (collect p f : ℂ) = orbit p (fun i => (f i : ℂ)) := by
  by_cases e : singlePair p.1 <;> simp only [collect,orbit,e,if_true,if_false,
    Int.cast_add,Int.cast_zero]

theorem cast_term (i j : Row) :
    (term i j : ℂ) = (repeatBlock W - ptIn S) i j := by
  by_cases h : i.1 = j.1 <;>
    simp only [term,W,S,repeatBlock,ptIn,Matrix.of_apply,Matrix.sub_apply,read_apply,h,
      if_true,if_false,Int.cast_sub,Int.cast_zero]

theorem lift_equation : gather (repeatBlock W - ptIn S) = P + ptOut R := by
  ext p q : 1
  have h := congrArg (fun x : ℤ => (x : ℂ)) (lift_checked p q)
  simp only [lhs,rhs,cast_collect,cast_term,Int.cast_add] at h
  exact h

theorem square_block : BlockPositive W :=
  block_of_lift lift_equation (psdP.submatrix pairNo) (psdR.submatrix pairNo)
    (psdS.submatrix rowNo)

theorem trace_witness : H.trace = (1000718:ℂ) := by
  have h := congrArg (fun x : ℤ => (x : ℂ)) traceH_checked
  simp only [subtotal_fin,Int.cast_sum,Int.cast_ofNat] at h
  refine Eq.trans ?_ h
  exact Fintype.sum_equiv site _ _ (fun _ => rfl)

theorem negative_pairing : (W*H).trace = (-69222129:ℂ) := by
  have h := congrArg (fun x : ℤ => (x : ℂ)) traceWH_checked
  simp only [subtotal_fin,Int.cast_sum,Int.cast_neg,Int.cast_ofNat,Int.cast_mul] at h
  rw [trace_pairs,Fintype.sum_prod_type]
  refine Eq.trans ?_ h
  apply Fintype.sum_equiv site
  intro i
  exact Fintype.sum_equiv site _ _ (fun _ => rfl)

theorem indecomposable_square : ¬Decomposable (square C) := by
  intro bad
  rw [square_entries] at bad
  have h := ppt_dual bad ppt_witness
  rw [negative_pairing,Complex.nonneg_iff] at h
  norm_num at h

/-- The displayed 6-by-6 witness: one copy decomposable, its regrouped
tensor square positive but not decomposable. Positivity quantifies over
*all* complex PSD input matrices on two qubits. The action identity binds
the regrouping to ordinary tensor products on both copies. -/
theorem qubit_qutrit :
    Decomposable C ∧ Positive (action C) ∧
    (∀ X Y, action (square C) (tensor X Y) = tensor (action C X) (action C Y)) ∧
    Positive (action (square C)) ∧ ¬Decomposable (square C) := by
  have h := decomposable_hermitian choi_decomposable
  refine ⟨choi_decomposable,positive_of_block h (decomposable_block choi_decomposable),
    square_action C,positive_of_block (square_hermitian h) ?_,indecomposable_square⟩
  rw [square_entries]
  exact square_block

end FormalResearch.Quantum.Data23
