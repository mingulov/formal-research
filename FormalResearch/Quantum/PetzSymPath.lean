import FormalResearch.Quantum.PetzSymPair
import FormalResearch.Quantum.PetzPath
import FormalResearch.Quantum.PetzZ

/-!
# A classical path at fixed output-side entropy

Move the first crossover from zero to the desired value. The
first cost increases; a one-dimensional flag fixes it exactly.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

variable {m : ℕ} {r s H G : ℝ}


theorem sym_swap (m : ℕ) (r : ℝ) : Swaps (sym₀ m r) (sym₁ m r) := by
  refine ⟨mat 0 1 1 0,?_,?_⟩
  · rw [mat_mul]
    norm_num
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat]
  · rw [sym₀,sym₁,bsc₀,bsc₁,Matrix.mul_smul,Matrix.smul_mul,diag_pow,diag_pow,mat_mul,mat_mul]
    simp

theorem sym_start (hm : 0 < m) : ErasureExperiment (sym₀ m 0) (sym₁ m 0) := by
  apply reveal_erased (sym_fair le_rfl (by norm_num) m).1
  rw [sym₀,sym₁,bsc₀,bsc₁,Matrix.smul_mul,Matrix.mul_smul,diag_pow,diag_pow,mat_mul]
  have z : mat 0 0 0 0 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat]
  simp [hm.ne',z]

theorem sym_path (hm : 1 < m) (a : 0 ≤ r) (b : r ≤ 1/2) (c : 0 ≤ s) (d : s ≤ 1/2) :
    Path m (sym₀ m) (sym₁ m) (sym₀ m s) (sym₁ m s) r := by
  have n : 0 < m := by omega
  have f (x) (hx : x ∈ Set.Icc 0 r) := z_pos hx.1 (hx.2.trans b) m
  have t := z_pos c d m
  refine ⟨a,fun x hx => sym_fair hx.1 (hx.2.trans b) m,fun x _ => sym_swap m x,
    sym_start n,?_,?_,?_,?_⟩
  · refine ((continuousOn_const (c := (1:ℝ))).div (z_cont m).continuousOn
      (fun x hx => (f x hx).ne')).congr ?_
    intro x hx
    exact symmetric_cost hx.1 (hx.2.trans b) n
  · have g : Continuous (fun x => z m (conv x s)) := by unfold z conv; fun_prop
    refine (g.continuousOn.div ((z_cont m).continuousOn.mul (continuousOn_const (c := z m s)))
      (fun x hx => (mul_pos (f x hx) t).ne')).congr ?_
    intro x hx
    exact symmetric_joint hx.1 (hx.2.trans b) c d n
  · intro x hx
    rw [symmetric_cost hx.1 (hx.2.trans b) n,symmetric_cost a b n]
    exact one_div_le_one_div_of_le (z_pos a b m)
      ((z_decreasing hm).antitoneOn ⟨hx.1,hx.2.trans b⟩ ⟨a,b⟩ hx.2)
  · rcases b.eq_or_lt with h|h
    · right
      subst r
      apply full_erased (sym_fair (by norm_num) le_rfl m).1
      rw [sym₀,sym₁,bsc₀,bsc₁,show (1:ℝ)-1/2 = 1/2 by norm_num]
    · left
      have g := one_div_lt_one_div_of_lt (z_pos (by norm_num) le_rfl m)
        (z_decreasing hm ⟨a,b⟩ ⟨by norm_num,le_rfl⟩ h)
      rw [z_right,one_div ((2:ℝ)/2^m),inv_div] at g
      rw [symmetric_cost a b n]
      exact g

end FormalResearch.Quantum.Renyi.Petz
