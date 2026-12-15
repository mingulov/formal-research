import FormalResearch.Quantum.PetzAllErasure
import FormalResearch.Quantum.PetzMixture

/-!
# The erasure endpoint in entropy coordinates

The logarithm contains the final additive term. Positivity follows
from the actual CNOT cost, not a division-by-zero convention.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

variable {m : ℕ} {r s H G : ℝ}


theorem floor_formula {x y w : ℝ} (a : 0 < x) (b : 0 < y) (c : 0 < w)
    (hm : 1 < m) (h : w = 1+2/(2^m-2)*(x-1)*(y-1)) :
    log w/((m:ℝ)-1) = floorH m (log x/((m:ℝ)-1)) (log y/((m:ℝ)-1)) := by
  let z := (2/2^m-1/x)*(2/2^m-1/y)/(1-2/2^m)+2/2^m
  have e : w = x*y*z := h.trans (erased_factor a b (power_gt hm))
  have p := pos_of_mul_pos_right (e ▸ c : 0 < x*y*z) (mul_pos a b).le
  have n : (1:ℝ) < m := by exact_mod_cast hm
  have f (t : ℝ) (g : 0 < t) :
      exp ((1-(m:ℝ))*(log t/((m:ℝ)-1))) = 1/t := by
    rw [← neg_sub (m:ℝ) 1,neg_mul,mul_div_cancel₀ _ (by linarith : (m:ℝ)-1 ≠ 0),
      Real.exp_neg,Real.exp_log g,one_div]
  rw [e,Real.log_mul (by positivity) p.ne',Real.log_mul a.ne' b.ne',floorH,f x a,f y b]
  dsimp only [bec]
  change (log x+log y+log z)/_ = _+_-log z/(1-(m:ℝ))
  rw [← neg_sub (m:ℝ) 1,div_neg_eq_neg_div]
  ring

theorem erasure_endpoint (s : State P Q) (t : State R S)
    (e : ErasureExperiment P Q) (hm : 1 < m) :
    up m (cnot P Q R S) = floorH m (up m (cq P Q)) (up m (cq R S)) := by
  have n : 0 < m := by omega
  have a : 0 < upK m (cq P Q) := by
    rw [cost_eq m s.left s.right]
    exact cost_pos n s.left s.right s.norm
  have b : 0 < upK m (cq R S) := by
    rw [cost_eq m t.left t.right]
    exact cost_pos n t.left t.right t.norm
  exact floor_formula a b (cnot_positive s t n) hm (erased_joint s t e hm)

end FormalResearch.Quantum.Renyi.Petz
