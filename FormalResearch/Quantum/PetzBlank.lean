import FormalResearch.Quantum.PetzFlagCNOT

/-!
# The one-dimensional common block

The identical fair branches encode a single erasure flag. Pairing this
block with an erasure experiment remains an erasure at every weight.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

variable {m : ℕ} {r s H G : ℝ}


def blank : Sq (Fin 1) := half 1

theorem blank_fair : FairBit blank blank := by
  have p : blank.PosSemidef := PosSemidef.one.smul (by norm_num : (0:ℝ) ≤ 1/2)
  have e : blank.trace = 1/2 := by norm_num [blank,half,trace_smul,Complex.real_smul]
  exact ⟨⟨p,p,by rw [trace_add,e]; norm_num⟩,e,e⟩

theorem blank_swap : Swaps blank blank := ⟨1,by simp,by simp⟩

theorem blank_cost (hm : 0 < m) : upK m (cq blank blank) = 2^m/2 := by
  have p := blank_fair.1
  rw [cost_eq m p.left p.right,cost,← two_smul ℝ (root m blank),smul_pow,
    root_power p.left hm,trace_smul,Complex.smul_re,smul_eq_mul,blank_fair.2.1]
  norm_num
  ring

omit [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] in
theorem direct_zero : direct (0 : Sq ι) (0 : Sq κ) = 0 := by
  ext i j
  cases i <;> cases j <;> rfl

omit [DecidableEq ι] in
theorem erased_flag (a : 0 ≤ r) (b : r ≤ 1) (h : ErasureExperiment P Q) :
    ErasureExperiment (flag r P blank) (flag r Q blank) := by
  obtain ⟨A,B,C,⟨p,q,u,d,e,f⟩,i,j⟩ := erasure_scale h a
  let W := (1-r) • blank
  have w : W.PosSemidef := blank_fair.1.left.smul (sub_nonneg.mpr b)
  refine ⟨direct A (0 : Sq (Fin 1)),direct B (0 : Sq (Fin 1)),direct C W,
    ⟨direct_pos p PosSemidef.zero,direct_pos q PosSemidef.zero,direct_pos u w,?_,?_,?_⟩,?_,?_⟩
  · rw [direct_mul,d,Matrix.zero_mul,direct_zero]
  · rw [direct_mul,e,Matrix.zero_mul,direct_zero]
  · rw [direct_mul,f,Matrix.zero_mul,direct_zero]
  · rw [direct_add,zero_add,flag,i]
  · rw [direct_add,zero_add,flag,j]

omit [DecidableEq ι] in
theorem reveal_erased (h : State P Q) (p : P*Q = 0) : ErasureExperiment P Q :=
  ⟨P,Q,0,⟨h.left,h.right,PosSemidef.zero,p,Matrix.mul_zero _,Matrix.mul_zero _⟩,
    (add_zero _).symm,(add_zero _).symm⟩

omit [DecidableEq ι] in
theorem full_erased (h : State P Q) (p : P = Q) : ErasureExperiment P Q := by
  subst Q
  exact ⟨0,0,P,⟨PosSemidef.zero,PosSemidef.zero,h.left,Matrix.zero_mul _,Matrix.zero_mul _,
    Matrix.zero_mul _⟩,(zero_add _).symm,(zero_add _).symm⟩

end FormalResearch.Quantum.Renyi.Petz
