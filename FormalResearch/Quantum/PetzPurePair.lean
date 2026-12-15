import FormalResearch.Quantum.PetzOverlap
import FormalResearch.Quantum.PetzSymPair

/-!
# Joint Petz cost for pure-state pairs

Tensoring the branches multiplies the overlaps. Either pairing has
the same trace power, at all positive integer denominators.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

variable {m : ℕ} {r s H G : ℝ}


theorem phase_overlap (a : 0 ≤ r) (b : r ≤ 1/2) :
    Overlap (ket r) (mirror r) (1-2*r) := by
  have x := Real.sq_sqrt a
  have y := Real.sq_sqrt (show 0 ≤ 1-r by linarith)
  have p := congrArg (fun u : ℝ => (u:ℂ)) x
  have q := congrArg (fun u : ℝ => (u:ℂ)) y
  push_cast at p q
  constructor <;> simp [ket,mirror,dotProduct,Fin.sum_univ_two]
  · linear_combination q + p
  · linear_combination q + p
  · linear_combination q - p
  · linear_combination q - p

theorem overlap_product (r s : ℝ) (m : ℕ) :
    (1+(1-2*r)*(1-2*s))^m + (1-(1-2*r)*(1-2*s))^m = 2^m*z m (conv r s) := by
  rw [show 1+(1-2*r)*(1-2*s) = 2*(1-conv r s) by unfold conv;ring,
    show 1-(1-2*r)*(1-2*s) = 2*conv r s by unfold conv;ring,mul_pow,mul_pow,z]
  ring

theorem phase_joint (a : 0 ≤ r) (b : r ≤ 1/2) (c : 0 ≤ s) (d : s ≤ 1/2)
    (hm : 0 < m) :
    upK m (cnot (phase₀ r) (phase₁ r) (phase₀ s) (phase₁ s)) =
      2^m/2*z m (conv r s) := by
  have e := phase_overlap a b
  have f := phase_overlap c d
  have h := phase_fair a b
  have k := phase_fair c d
  rw [phase₀,phase₁,phase₀,phase₁,cnot_cost m h.hp h.hq k.hp k.hq,
    ray_root _ h.lt hm,ray_root _ h.rt hm,ray_root _ k.lt hm,ray_root _ k.rt hm,
    scale_cnot,weight_power (by norm_num) hm,xorZero,xorOne,
    joint_ray,joint_ray,joint_ray,joint_ray,(e.joint f).trace hm,(e.joint f.flip).trace hm,
    overlap_product]
  ring

end FormalResearch.Quantum.Renyi.Petz
