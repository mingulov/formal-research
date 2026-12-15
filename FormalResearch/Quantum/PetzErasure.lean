import FormalResearch.Quantum.PetzOrthogonal

/-!
# Exact erasure rigidity for the up-arrow lower bound

Eliminate transformed states from the equality statement. All three
sectors live on the original input spaces.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {m : ℕ} {u : ℝ}

theorem sand_sub (m : ℕ) (P Q : Sq ι) :
    sandwich m (P+Q) P - sandwich m (P+Q) Q = bias m P Q := by
  simp only [bias,sandwich,← Matrix.sub_mul,← Matrix.mul_sub]

theorem sand_erasure_iff (hp : P.PosSemidef) (hq : Q.PosSemidef) (hm : 0 < m) :
    ErasureExperiment (sandwich m (P+Q) P) (sandwich m (P+Q) Q) ↔
      ErasureExperiment P Q := by
  rw [erasure_experiment_iff,sum_sandwich,sand_sub]
  refine ⟨fun h => to_original hm hp hq (split_cubic h),fun h => ?_⟩
  obtain ⟨a,b,c,d⟩ := coordinate_psd m hp hq
  have k := rescale_cubic (split_cubic (erasure_experiment_iff.mp h)) (exponent m)
  exact (to_ternary a b c d k).split a b

theorem Match.erasure (s : Match m P Q A B u) (hm : 0 < m) :
    ErasureExperiment A B ↔ ErasureExperiment P Q := by
  rw [← sand_erasure_iff s.down.left s.down.right hm,s.zero,s.one]
  constructor
  · intro h
    have e := erasure_scale h (inv_nonneg.mpr s.pos.le)
    rw [inv_smul_smul₀ s.pos.ne',inv_smul_smul₀ s.pos.ne'] at e
    have g := erasure_pow e hm
    rwa [root_power s.petz.left hm,root_power s.petz.right hm] at g
  · exact fun h => erasure_scale (erasure_root h hm) s.pos.le

theorem hgt_V_17_bec_iff (s : State P Q) (t : State R S) (lo : 4 ≤ m) (hi : m ≤ 7) :
    up m (cnot P Q R S) = floorH m (up m (cq P Q)) (up m (cq R S)) ↔
      ErasureExperiment P Q ∨ ErasureExperiment R S := by
  have n : 0 < m := by omega
  have a := lifted_match n s
  have b := lifted_match n t
  exact (a.bec b lo hi).2.trans (or_congr (a.erasure n) (b.erasure n))


end FormalResearch.Quantum.Renyi.Petz
