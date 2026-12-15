import FormalResearch.Quantum.PetzSectorCost

/-!
# Exact erasure endpoint at every integer denominator

This is an equality on the erasure family, not a necessity statement
for any unconstrained order. Either input may have arbitrary priors.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

variable {m : ℕ} {r s H G : ℝ}


theorem erased_joint (s : State P Q) (t : State R S)
    (e : ErasureExperiment P Q) (hm : 1 < m) :
    upK m (cnot P Q R S) =
      1+2/(2^m-2)*(upK m (cq P Q)-1)*(upK m (cq R S)-1) := by
  obtain ⟨A,B,C,h,rfl,rfl⟩ := e
  have n : 0 < m := by omega
  have f : State S R := ⟨t.right,t.left,by rw [add_comm]; exact t.norm⟩
  have p := three_cost h t n
  have q := three_cost h f n
  rw [show cost m S R = cost m R S by unfold cost;rw [add_comm]] at q
  have x := congrArg Complex.re s.norm
  have y := congrArg Complex.re t.norm
  simp only [trace_add,Complex.add_re,Complex.one_re] at x y
  have z := (sub_pos.mpr (power_gt hm)).ne'
  rw [cnot_cost m s.left s.right t.left t.right,p,
    show xorOne (root m (A+C)) (root m (B+C)) (root m R) (root m S) =
      xorZero (root m (A+C)) (root m (B+C)) (root m S) (root m R) from rfl,
    q,cost_erasure h n s.norm,cost_eq m t.left t.right,add_sub_cancel_left,
    ← mul_assoc,div_mul_cancel₀ _ z]
  linarith [congrArg (fun z => A.trace.re*z) y,congrArg (fun z => B.trace.re*z) y]

theorem erased_factor {x y d : ℝ} (a : 0 < x) (b : 0 < y) (c : 2 < d) :
    1+2/(d-2)*(x-1)*(y-1) =
      x*y*((2/d-1/x)*(2/d-1/y)/(1-2/d)+2/d) := by
  have g : 0 < d := by linarith
  have h : 0 < 1-2/d := sub_pos.mpr ((div_lt_one g).mpr c)
  have f := sub_pos.mpr c
  field_simp
  ring

end FormalResearch.Quantum.Renyi.Petz
